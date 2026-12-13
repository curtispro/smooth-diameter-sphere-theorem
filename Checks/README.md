# Curvature calculations for Appendix A

These scripts compare coordinate curvature with the frame formulas in the paper.
They start from the metric derivatives written in the code. They run independently
of Lean and require no external data. The comparisons concern local identities.
They do not establish the curvature bounds or the global theorems.

## Reproduce the output

The reference run used CPython 3.12.16 and the versions in
[requirements.txt](requirements.txt). In a POSIX shell, start at the repository
root and run the following commands. The first two commands after `work=…` create
a virtual environment and install the dependencies.

```sh
set -e
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
"$work/venv/bin/python" -m pip install -r Checks/requirements.txt
for script in check_connection_jets.py check_band_jets.py cap_nonzero.py
do
    "$work/venv/bin/python" -I "Checks/$script"
done > "$work/output.txt"
diff -u Checks/expected-output.txt "$work/output.txt"
```

A successful run exits with status zero and produces no differences from
[expected-output.txt](expected-output.txt). The `-I` flag ignores Python
environment variables, including `PYTHONOPTIMIZE`. Keep assertions enabled.
The last script rejects `-O` and `-OO`.

## What each comparison covers

- [check_connection_jets.py](check_connection_jets.py) uses SymPy at a cap
  point where the connection form vanishes in the chosen gauge. It compares all
  36 × 36 ordered pairs of bivector basis elements in dimension nine. The two
  numbers in each output key count the vertical slots in the first and second
  pairs.
- [check_band_jets.py](check_band_jets.py) uses SymPy on the changing annulus
  in dimension seven. It compares all 21 × 21 entries, grouped by total angular
  slot count. It also checks the sign and factor of two in the tilted-plane
  cross term and all 36 entries of the normalized Riccati formula.
- [cap_nonzero.py](cap_nonzero.py) supplements the symbolic calculations with
  128 samples at nonzero connection values. NumPy generates the inputs from
  seeds 0 through 127. Python integers in object arrays keep the arithmetic
  exact. Each trial compares six curvature blocks and checks tensor symmetries.
  The last output line groups the trials by fiber radius `r`. These are finite
  tests, so they provide no symbolic identity for arbitrary inputs.

The cap scripts place the slots in the order ⟨R(i,j)k,l⟩. The annulus script
uses ⟨R(i,j)l,k⟩, so a diagonal bivector entry gives the sectional numerator.
