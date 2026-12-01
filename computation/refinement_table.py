"""Print the LaTeX table of all resolutions of the seven-vertex example."""
from decimal import Decimal, localcontext
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "E03"))
from verify_refinement import local_cost


def options(masses):
    values = tuple(map(Decimal, masses))
    indices = tuple(range(len(values)))
    entries = [("retain", local_cost(indices, values)[:2])]
    for pair in combinations(indices, 2):
        other = next(i for i in indices if i not in pair)
        label = f"{values[pair[0]]}+{values[pair[1]]}"
        entries.append((label, local_cost((pair, other), values)[:2]))
    return entries


def score(outer, inner):
    return (outer[0] + inner[0]) / (outer[1] + inner[1])


def main():
    with localcontext() as ctx:
        ctx.prec = 70
        outer = options([10, 1, 2])
        inner = options([1, 2, 3])
        matrix = [score(a, b) for _, a in outer for _, b in inner]
        print(r"\begin{tabular}{lrrrr}\toprule")
        print("Root action & " + " & ".join(label for label, _ in inner) + r" \\ \midrule")
        for label, a in outer:
            row = []
            for _, b in inner:
                value = score(a, b)
                numeral = f"{value:.6f}"
                if value in (min(matrix), max(matrix)):
                    numeral = r"\textbf{" + numeral + "}"
                row.append(numeral)
            print(label + " & " + " & ".join(row) + r" \\")
        print(r"\bottomrule\end{tabular}")


if __name__ == "__main__":
    main()
