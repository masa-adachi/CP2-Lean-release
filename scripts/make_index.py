"""Build INDEX.md from module imports, headings and explicit theorem declarations.

This is a navigation aid. Audit.lean and ApiSnapshot.lean use the environment
itself for verification. All paths are relative to the project root.
"""
from functools import lru_cache
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
ENTRIES = ("ManuscriptConclusion", "ManuscriptFlow", "ManuscriptLocal",
           "ManuscriptSmooth", "RealPlaque", "HolomorphicCollar",
           "RationalSlope", "ExtensionCriteria", "ProjectiveTools",
           "PencilTheorem", "PencilSurfaceRegular", "PencilAnalyticSlice",
           "PencilAnalyticConclusion", "PencilFinal", "PencilOrdinaryLimits",
           "PencilTwoRegions", "PencilCommonTrace", "PencilCriticalAssembly",
           "PencilExceptionalMetric", "PencilSurvivorSeparation",
           "PencilCriterion", "PencilParametric", "PencilConstruction",
           "PencilAssembly", "PencilSolved", "PencilSelection",
           "PencilReference", "PencilDensity", "PencilChamber", "PencilCuts",
           "PencilCritical", "PencilCenterGluing", "PencilConclusion", "PencilGeometry",
           "PencilIteration",
           "PencilFiber", "PencilTrace", "PencilBoundary", "PencilStokes")
IMPORTS = re.compile(r"^import Levi\.([\w.]+)", re.M)
THEOREMS = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)?((?:(?:noncomputable|private|protected|local|scoped)\s+)*)"
    r"(?:theorem|lemma)\s+([^\s(:{\[]+)", re.M)
COMMENTS = re.compile(r"/-.*?-/|--[^\n]*", re.S)


def module_files(root):
    return {".".join(path.relative_to(root / "Levi").with_suffix("").parts): path
            for path in sorted((root / "Levi").rglob("*.lean"))}


def index(root):
    files = module_files(root)
    texts = {name: path.read_text(encoding="utf-8") for name, path in files.items()}
    imports = {k: IMPORTS.findall(v) for k, v in texts.items()}

    @lru_cache(None)
    def closure(name):
        return {name}.union(*(closure(k) for k in imports[name]))

    def link(name):
        return f"[{name}]({files[name].relative_to(root).as_posix()})"

    total = sum(len(text.splitlines()) for text in texts.values())
    details = []
    count = private = 0
    for name, text in texts.items():
        title = re.search(r"^(?:/-!\s*)?# (.*?)(?: -/)?$", text, re.M)
        caption = f" — {title[1]}" if title else ""
        details.append(f"## {link(name)}{caption}\n")
        if imports[name]:
            details.append("Direct project dependencies: " + ", ".join(map(link, imports[name])) + "\n")
        decls = THEOREMS.findall(COMMENTS.sub("\n", text))
        count += len(decls)
        private += sum("private" in mods for mods, _ in decls)
        if decls:
            details.append(" · ".join(f"`{n}`" + (" (private)" if "private" in mods else "")
                                     for mods, n in decls) + "\n")
    header = [
        "# CP² formalization — module and theorem index\n",
        "[Getting started](README.md) · [Main signatures](reports/Signatures.txt) · [Axiom audit](reports/Verification.txt)\n",
        f"The {len(files)} modules in `Levi/` contain {total:,} lines and {count:,} explicit "
        f"theorem and lemma declarations, of which {private:,} are private. Names appear as written at their declaration sites.\n",
        "## Main modules\n",
        "Counts include distinct transitive imports within this project and exclude the module itself and external libraries.\n",
        "| Module | Project dependencies |", "|---|---:|",
        *(f"| {link(name)} | {len(closure(name)) - 1} |" for name in ENTRIES), ""]
    return "\n".join(header + details)


if __name__ == "__main__":
    result = index(ROOT)
    target = ROOT / "INDEX.md"
    if sys.argv[1:] == ["--check"]:
        if result != target.read_text(encoding="utf-8"):
            sys.exit("INDEX.md is stale. Run python3 scripts/make_index.py")
    elif not sys.argv[1:]:
        target.write_text(result, encoding="utf-8")
    else:
        sys.exit("Usage: python3 scripts/make_index.py [--check]")
