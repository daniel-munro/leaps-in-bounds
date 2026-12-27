# Equiangular lines

- **Limit of the witness format.** A Seidel-matrix witness needs an integer `lambda`. For d = 3 that gives at most 4 lines, against the 6 diagonals of the icosahedron (angle arccos(1/√5)), which needed a Lean proof.
- Other upper bounds are computer-assisted in the literature: characteristic-polynomial enumeration in greaves-et-al-2020, greaves-et-al-2021 and greaves-syatriadi-2022 (code at github.com/grwgrvs), and lattice embeddings in djaljapayan-et-al-2026 (code at github.com/Wideep886/Equiangular_Lines_Maxima). Formalizing them in Lean would be a large project.
- For d = 42, 288 is the relative bound at angle arccos(1/7), so a better lower bound than the known 276 would need more than 276 lines at that angle in R^42 (Lin and Yu found 248).
