"""Build the web and print editions, resolving declaration links with Lean."""
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SRC = HERE / "src"
WEB = HERE / "web"
PRINT = HERE / "print"
REPO = "https://github.com/Sobral-Aelson/FourDimensions"
DECL = r"FourDimensions(?:\.\w+)+"


def sources(names):
    """Ask the compiled environment for the defining module of each name."""
    if not names or not all(re.fullmatch(DECL, n) for n in names):
        raise ValueError("Empty declaration list or malformed Lean name")
    modules = sorted(p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".")
                     for p in (ROOT / "FourDimensions").rglob("*.lean"))
    probe = "module\nimport Lean\n" + "".join(f"import all {m}\n" for m in modules)
    probe += """
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names : Array Name := #[NAMES]
  for name in names do
    let some idx := env.getModuleIdxFor? name | throwError "Unknown declaration {name}"
    let mod := env.header.moduleNames[idx]!
    liftIO <| IO.println s!"{name} {mod}"
""".replace("NAMES", ", ".join("`" + n for n in sorted(names)))
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, env=env,
                          input=probe, stdout=subprocess.PIPE, text=True)
    if proc.returncode:
        raise SystemExit(proc.stdout)
    links = {}
    for line in proc.stdout.splitlines():
        name, mod = line.split()
        if mod not in modules:
            raise ValueError(f"Unexpected source for {name}: {mod}")
        links[name] = f"{REPO}/blob/main/{mod.replace('.', '/')}.lean"
    if links.keys() != names:
        raise ValueError("Incomplete Lean declaration index")
    return links


def prepare():
    """Read the paper edition in order and check the printed dependency links."""
    book = (SRC / "blueprint.tex").read_text(encoding="utf-8")
    abstract = book.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
    body = book.split(r"\tableofcontents")[1].split(r"\end{document}")[0]
    body = re.sub(r"\\texorpdfstring\{(\\texttt\{[^}]+\}[^}]*)\}\{[^}]+\}", r"\1", body)
    body = body.replace(r"\clearpage", "")
    nodes = re.findall(r"\\input\{nodes/(\w+)\}", body)
    if nodes != re.findall(r"\\label\{node:(\w+)\}", body):
        raise ValueError("Each subsection must have a matching node label and file")
    if set(nodes) != {p.stem for p in (SRC / "nodes").glob("*.tex")}:
        raise ValueError("Node inventory mismatch")
    labels, targets, results = {}, {}, {}
    for name in nodes:
        tex = (SRC / "nodes" / (name + ".tex")).read_text(encoding="utf-8")
        label, = re.findall(r"\\label\{([^}]+)\}", tex)
        if label in labels or name in labels.values():
            raise ValueError(f"Duplicate step: {name}")
        deps = [d.strip() for group in re.findall(r"\\uses\{([^}]+)\}", tex)
                for d in group.split(",")]
        if [labels[d] for d in deps] != re.findall(r"\\noderef\{(\w+)\}", tex):
            raise ValueError(f"Graph and printed references disagree at {name}")
        labels[label] = name
        decls, = re.findall(r"\\lean\{([^}]+)\}", tex)
        files = re.findall(r"\\leanfile\{([^}]+)\}\{([^}]+)\}", tex)
        if name not in {d.strip().split(".")[-1] for d in decls.split(",")}:
            raise ValueError(f"Missing principal declaration at {name}")
        for decl, (path, short) in zip(decls.split(","), files, strict=True):
            decl = decl.strip()
            if short.replace(r"\_", "_") != decl.split(".")[-1]:
                raise ValueError(f"Incorrect printed name for {decl}")
            targets[decl] = f"{REPO}/blob/main/FourDimensions/{path}.lean"
        paper = re.search(r"\\begin\{\w+\}\[((?:Theorem|Proposition|Lemma|Remark) \d+\.\d+)\]", tex)
        if paper:
            results[label] = paper[1]
    if len(results) != 12 or set(results.values()) != set(re.findall(r"\(paper, ([^)]+)\)", body)):
        raise ValueError("Mismatch in the twelve manuscript results")
    (SRC / "web-body.tex").write_text(abstract + "\n" + body, encoding="utf-8")
    return labels, targets, results


def finish_web(labels, targets, results):
    graph = WEB / "dep_graph_document.html"
    html = graph.read_text(encoding="utf-8")
    if set(re.findall(r'<div class="thm" id="([^"]+)"', html)) != labels.keys():
        raise ValueError("Graph and document labels disagree")
    # Replace short graph labels with paper names, distinguishing for
    # instance the two uses of 'periodic' in the project.
    rows = []
    for label, title in sorted(results.items(), key=lambda item: item[1].split()[-1]):
        pattern = rf'("{re.escape(label)}"\s*\[.*?\blabel=)[^,]+,'
        html, count = re.subn(pattern, rf'\g<1>"{title}",', html, count=1)
        if not count:
            raise ValueError(f"Missing graph node {label}")
        filename, = [p.name for p in WEB.glob("sec*.html")
                     if f'id="{label}"' in p.read_text(encoding="utf-8")]
        rows.append(f'<li><a href="{filename}#{label}"><b>{title}</b> '
                    f'<code>{labels[label]}</code></a></li>')
    graph.write_text(html, encoding="utf-8")
    for page in WEB.glob("*.html"):
        html = page.read_text(encoding="utf-8")
        # Use verified source modules without requiring a doc-gen server.
        html = re.sub(r"\./find/#doc/(" + DECL + r")", lambda m: targets[m[1]], html)
        if page.name == "index.html":
            toc = ('<h2>The twelve results</h2><ul class="results">' + "".join(rows)
                   + '</ul><p><a href="dep_graph_document.html">Explore the dependency graph</a></p>')
            html = html.replace("</div> <!--main-text -->", toc + "</div> <!--main-text -->")
        page.write_text(html, encoding="utf-8")


def main():
    for folder in (WEB, PRINT):
        folder.mkdir(exist_ok=True)
    labels, targets, results = prepare()
    if sources(set(targets)) != targets:
        raise ValueError("Printed Lean source paths do not match the compiled environment")
    subprocess.run(["plastex", "-c", "plastex.cfg", "web.tex"], cwd=SRC, check=True)
    if set((HERE / "lean_decls").read_text(encoding="utf-8").splitlines()) != targets.keys():
        raise ValueError("Rendered and source declarations disagree")
    finish_web(labels, targets, results)
    subprocess.run(["latexmk", "-output-directory=../print"], cwd=SRC, check=True)
    print(f"Verified {len(targets)} declarations across {len(labels)} blueprint steps.")


if __name__ == "__main__":
    main()
