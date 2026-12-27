# Erdős unit distance problem

## Lower bounds

- A beam search in the Moser lattice from a single point, adding one lattice point at a time (keeping 400 graphs per size, with two rounds of backward passes that delete a point), matches the records for n ≤ 28 except n = 27 (it reaches 80, like plain beam search in Engel et al.), and falls short at n = 29 (88) and 30 (92). Minkowski sums of three unit triangles of the lattice did better there.
- Engel et al. searched the Moser lattice up to n = 100 with no improvement for n ≤ 30.
- One of Alexeev, Mixon and Parshall's densest 17-vertex graphs isn't in the Moser ring, so searches beyond the lattice (other lattices with many unit vectors, Ruhland arXiv:2410.16172, Radchenko 2021) could be worth trying for 22 ≤ n ≤ 30.

## Upper bounds

- Turán's theorem with the four-clique exclusion gives ⌊n²/3⌋, which is sharp for up to four points. Already at five points it allows eight edges, so the four-clique exclusion alone cannot give the sharp bound of seven.
- Alexeev, Mixon and Parshall's bounds are computer-assisted (enumerating graphs free of 74 forbidden subgraphs, then a custom embedding solver), and Ágoston and Pálvölgyi's for 22 ≤ n ≤ 30 come from a crossing-number inequality (the proposition in their Section 6), which could be more tractable to formalize, though it rests on a multigraph crossing lemma.
