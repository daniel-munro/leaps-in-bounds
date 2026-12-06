# Degree-diameter notes

## Initial lower bounds for d up to 20 and k up to 10 (2026-11)

Every constant from d = 4 to 20 and k = 3 to 10 without a verified lower bound got one from a random Cayley graph of a metacyclic group: Z_m ⋊ Z_s with product (a, b)(c, e) = (a + r^b c, b + e), where r^s ≡ 1 (mod m), and a random inverse-closed connection set of size at most d. The search was a small C program. Cayley graphs are vertex-transitive, so it needs only one BFS from the identity per candidate. For each order N it picks random (m, s, r) and random connection sets. Each certificate's notes give the group and connection set, so the graph can be rebuilt.

**Cap of 4000 vertices.** The checker in `scripts/certificates/families/degree_diameter.py` runs a bitset BFS from every vertex on Python big integers, which costs roughly n³/64 word operations. On a lightly loaded machine, n = 3000 takes about 8 s of CPU time and n = 4000 about 20 s. Bigger graphs fit easily within the 500 kB limit (sparse6 for n = 4000 and d = 20 is about 90 kB), so time is what limits them. With 112 certificates, 4000 vertices was the cap, so most of these constants have a bound of exactly 4000. That cap is far below the records (up to about 10¹¹). At n = 4000, a few thousand random tries usually found a graph at once. That worked for 97 of the 112, and for (6,6) and (13,4) with more tries.

**Constants below the cap**, from searching downward in N from min(4000, record) with a few thousand tries per order, plus a sparser second pass:

| (d,k) | found | record |
|---|---|---|
| (4,8) | 2943 | 3243 |
| (4,9), (5,7) | 3996 | 7884, 6000 |
| (5,6) | 1554 | 2836 |
| (7,5) | 2394 | 2810 |
| (8,5) | 3955 | 5334 |
| (10,4) | 2041 | 2556 |
| (11,4) | 2500 | 3645 |
| (12,4) | 3976 | 6156 |
| (17,3) | 1140 | 2210 |
| (18,3) | 1421 | 2210 |
| (19,3) | 1500 | 2783 |
| (20,3) | 1771 | 2796 |

At order exactly 4000, 10⁶ tries failed for (4,9), (5,7), (8,5) and (12,4), so those stayed just below the cap. For (5,6), 60000 tries at each order from 1600 to 2400 in steps of 16 found nothing. Metacyclic groups seem weak for degree 5 and diameter 6, or the search needs a better strategy than uniformly random generators. Diameter 3 with degree 17 to 20 is also well short of the records.

## Ideas

- A witness format for voltage lifts would reach records that `cayley-metacyclic` can't. Comellas' description pages present Yugeswardeenoo's entries as lifts over groups rather than Cayley graphs, and a lift of a base graph B over a group G has one orbit per vertex of B, so the diameter follows from |V(B)| searches instead of n, the same saving this format gets with |V(B)| = 1.
- The small-k constants (k = 3 and 4 with d ≥ 10) and (5,6), (7,5) are the ones where better constructions matter, because the records are within reach of the cap. Options: other group families (semidirect products with non-cyclic kernels, as in Loz's and the Exoo tables), hill-climbing on the connection set instead of independent random tries, and known algebraic constructions for diameter 3, such as voltage graphs over Brown polarity graphs.
- Cartesian products of existing witnesses (degrees add and diameters add) and undirected Kautz graphs were much worse than random Cayley graphs here, so they weren't used.

## Published record graphs imported (2026-11-14)

An AI agent (Claude) converted adjacency lists from Francesc Comellas's table (https://web.mat.upc.edu/francesc.comellas/delta-d/, files under desc_g/adjacencies/) to sparse6 for records up to about 7000 vertices, matching the value in the literature data here. The checker is faster than estimated above: 6000 vertices took 63 s, 6804 vertices 37 s. The table sometimes has newer records than the literature data here, such as (7,3) 176, (5,5) 660 and (6,3) 126; those weren't imported, since a certificate would claim their discovery. (Once the literature rows for them were added, all three were certified on 2026-12-01, from Yugeswardeenoo's and Mizuno's files.) Graphs given only inside SageMath scripts were read as text (sparse6 strings), not run. Not finished: (4,9) 7884, (9,5) 9020 and (14,4) 9720 (valid in a C check, but the Python check of 7884 was still running after 2 minutes when stopped for time). Missing or not tried: (7,3) 170, (7,4) 684 and (9,4) 1768 (404), (6,6) 8802 (the file holds an 8082-vertex graph), and (17..20,3).

## False twins and the hamming-lines format (2026-11-16)

Adding a false twin of a vertex (a new vertex joined to the same neighbors) keeps the diameter if it's at least 2, and raises by one the degree of each neighbor. So a graph of degree d and diameter k, with a set of S vertices whose neighborhoods are disjoint, gives N(d+1,k) >= n + S. Sami Hani Badaoui and Sarah Ellen Mary Vaughan used this on Dharunish Yugeswardeenoo's (16,5) graph on 159744 vertices, with S = 7936, for N(17,5) >= 167680. The same trick may lift other records by one degree; it only needs a large set of vertices pairwise at distance at least 3 in the record graph.

That graph is too big for sparse6 under the size limit, but it's made of 624 copies of the Hamming graph H(4,4) whose lines are matched in pairs, each pair joined as K_{4,4}, so the `hamming-lines` format stores only the matching and the clone sources (377 kB). See certificates/README.md. The degree-diameter checker now runs a numpy BFS from 512 vertices at a time, as bits of eight 64-bit words per vertex, instead of a Python big-integer BFS per vertex: the 167680-vertex graph takes about 2.5 minutes, and the 4000-vertex cap described above no longer applies.

## Literature review (2026-11-23)

The 2026 history for d <= 16 was rebuilt from the entry pages of Comellas' table (the "Former result" chains under each cell), the dated legend, and the authors' own deposits: Yugeswardeenoo's eight Zenodo records (October 25 to November 23), Rajiv's eight Zenodo papers, Mizuno's arXiv paper and GitHub repository (rmizuno42/ddp, whose results.json dates each graph), Bhakar's GitHub repository (f4t4nt/degree-diameter-graphs, commit dates), de Messieres' and Taghiyev's Zenodo records. Each step now has a day-level source, so same-month steps sort correctly. Things worth knowing for the next review:

- The table's (6,6) entry 8802 is a typo for 8082: the entry describes the incidence graph of H(5) (7812 vertices) plus 270 subdivision vertices, and the deposited file (Zenodo 23624117, deg6_diam6_n8082.txt) has 8082 lines. Gupta's (6,6) entry of September 8, 2026 is shown with order 2794, also a typo; its real order is unknown, so it isn't in the history.
- Entry pages for orders above about 20,000 lag the table (Comellas updates them monthly) and have no per-entry history for diameters 7 to 10. Intermediate steps there come only from dated deposits (Rajiv's papers, Yugeswardeenoo's and Taghiyev's Zenodo records, Bhakar's commits). Rajiv's tables also list "previous" values from the table, such as (8,7) 135621, (9,7) 286770, (11,7) 1031240, (7,9) 1223050 and (9,8) 1697688 (via the table, September 2026), whose finders weren't identified, so they're missing.
- Taghiyev's Zenodo record of November 10 (doi:10.5281/zenodo.24121859) has 19 records at diameters 7 to 10, but Comellas lists only (12,7) and (16,10). Yugeswardeenoo's record of November 23 has 8 more not yet in the table.
- Degrees 18 to 20 at diameter 3 had been missing the PolarStar graphs (Lakhotia et al., arXiv:2302.07217, 2023: 1830, 2128, 2394) and Isham-Lakhotia-Monroe-Petrini (arXiv:2608.27253, August 2026: 2340, 2470, 2600). These make Rajiv's July 2026 (18..20,3) graphs non-improvements, and (18,3) >= 2210 (from Rajiv's (17,3) graph by monotonicity) is no longer a step, so it was removed.
- Comellas' table now covers only degrees 3 to 16. For 17 to 20 the history is Loz-Pineda-Villavicencio 2010 (via the Combinatorics Wiki), PolarStar, Isham et al. and Rajiv's papers.
- Kerem Ozdemir's Zenodo record 23685374 (diameter-2 Cayley graphs for degrees 18 to 20 and more) improves only the Cayley table, not the general one.
- Second pass (same day), with the PDFs: Loz-Pineda-Villavicencio's Tables 1-9 match every d = 17-20 value here, including N(20,9) >= 12,951,451,931 (Table 8), so that value isn't a Wiki transcription error even though it equals Loz-Širáň's old (16,10) number. The paper is dated by its Advance Access (2009-11-04). Its (17,2) graph of order 274 is the EFH-Brown graph, now credited to Erdős-Fajtlowicz-Hoffman 1980. Bannai-Ito 1981 states the defect-1 nonexistence (for regular graphs) only in a closing remark, without a full proof; Jørgensen 1992, Conde-Gimbert 2009 and Miller-Pineda-Villavicencio 2009 confirm the upper bounds credited to them, now dated by their online or received dates.

## Literature review (2026-11-30)

A one-week follow-up to the 2026-11-23 review, covering what appeared after it. Comellas' table had been rebuilt on November 26 (file dated November 27), and his nine per-diameter entry pages are each dated separately: diameters 3, 5 and 8 were refreshed on November 29, diameter 9 on November 28, 2 on November 25, and 4, 6, 7 and 10 between November 23 and 24. Reading all nine, rather than only the main table, is what turned up the steps below; the main table shows one value per cell, so a record that was beaten within a day appears only in that cell's "Former result" chain.

Six new records and two older missing steps were added:

| (d,k) | order | found by | date |
|---|---|---|---|
| (11,2) | 108 | Mizuno (GitHub) | Nov 26 |
| (5,3) | 76 | de Messieres (Zenodo) | Nov 27 |
| (10,4) | 2632 | Comellas (table) | Nov 24 |
| (14,5) | 95735 → 95790 | Badaoui-Vaughan → Yugeswardeenoo | Nov 26, Nov 27 |
| (15,5) | 103207 → 103434 | Badaoui-Vaughan → Yugeswardeenoo | Nov 26, Nov 27 |
| (6,8) 80190, (6,10) 1407672, (7,8) 267512, (11,6) 191656 | | Yugeswardeenoo (Zenodo) | Nov 27 |
| (12,4) | 5184 | Amarel et al. (LANL, URSA) | Sep 18 |
| (7,9) | 1227774 | Yugeswardeenoo | Oct 7 |

Things worth knowing for the next review:

- **Mizuno's (11,2) = 108 is not in Comellas' table**, which still listed 106 on November 26. His `results.json` marks it `exceeds_table` and dates it 2026-11-26, matching the commit; every other result in that repository matches or is below the table. The graph is small enough to check directly, and it does check out: 108 vertices, 594 edges, 11-regular, diameter exactly 2 (`results/degree11-diameter2/certificate/graph.edges`). It is the one record here found outside the table's own channel, so the table alone would have missed it — worth checking the repository each time. It would also make an easy certificate.
- de Messieres' (5,3) = 76 was likewise checked from the deposited adjacency list: 76 vertices, 190 edges, 5-regular, diameter 3. Note its file is in the table's "raw adjacency list" format (first vertex of each row is adjacent to the rest), not the implicit one; read as implicit it looks 6-regular. It is the first improvement on Exoo's 72 since 1998.
- The two steps that had been missed were both findable only in the entry-page chains. **(12,4) 5184** is from the LANL/URSA team, whose source (`amarel-et-al-2026`) was already here for their (16,4) 16384 of the same day — only one of their two graphs had a row. **(7,9) 1227774** is Yugeswardeenoo's voltage lift over Z_51 ⋉ Z_12037, and 2 × 51 × 12037 = 1,227,774 confirms the order.
- Comellas' table legend lists Yugeswardeenoo's November 27 deposit as `(6,8), (6,10), (7,8), (11,6), (14,5), (16,5)`; the deposit (doi:10.5281/zenodo.24593415) holds six graphs and the last is **(15,5)**, not (16,5). The (16,5) entry is unchanged at 159744.
- The (8,6) entry page shows 40537, which is a typo: the table says 40637 and Yugeswardeenoo's November 23 deposit contains `deg8_diam6_n40637.txt`. The (6,6) page still shows the long-known 8802 typo for 8082. Entry-page orders are worth cross-checking against the author's own file names.
- Taghiyev's 19 records of November 10 were re-checked against `graphs.json` in doi:10.5281/zenodo.24121859: all 19 are in the history, and there is no newer version of that deposit.
- Nothing new on arXiv: the only degree-diameter-adjacent preprint since the last review is "An improved Moore bound for girths seven and eleven" (arXiv:2611.26037, 2026-11-19), which is about girth, so it belongs to the cage family. Bhakar's repository has had no commits since 2026-10-27.
- **combinatoricswiki.org is no longer usable.** It serves a Sectigo certificate for `*.grahameerskine.co.uk`, so the degree-diameter page can't be fetched, and the newest Wayback snapshot is 2026-11-15. Degrees 17 to 20, which Comellas' table does not cover, therefore rest on the Loz-Pineda-Villavicencio PDFs, PolarStar, Isham et al. and Rajiv's Zenodo papers (newest 2026-10-30). Zenodo's full-text search is close to useless for finding these deposits — searching author surnames returns unrelated work for every contributor except Yugeswardeenoo, whose name is rare enough. The reliable route is the table legend plus each author's own DOI series.

## Yugeswardeenoo's deposited graphs imported (2026-12-01)

An AI agent (Claude) converted 20 adjacency lists from six of Yugeswardeenoo's Zenodo deposits (versions 23691325, 24064364, 24150407, 24284158, 24400414 and 24478282; all CC BY 4.0) to sparse6, keeping the vertex numbering, for constants whose record in the history was above the best certificate. Each was checked for maximum degree and for diameter at most k, and also that its diameter isn't at most k - 1.

- 18 match the current record: (4,8) 3300, (4,9) 8001, (4,10) 19701, (5,6) 2860, (5,8) 18898, (6,3) 126, (6,6) 8082, (7,3) 176, (8,5) 5445, (8,6) 40637, (9,4) 1781, (11,4) 3684, (11,5) 37631, (13,3) 975, (13,4) 7290, (14,3) 1218, (15,4) 15552 and (16,4) 16848.
- 2 are below the record but above the certificate here: (10,4) 2629 (the record is Comellas' 2632, which has no file) and (14,4) 8443 (the record is Bhakar's 9720).
- Not imported: (12,5) 42352, whose sparse6 is 529 kB even with xz, just over the size limit. Renumbering its vertices might compress it enough.
- The DOIs in `literature/sources.yml` for these deposits are sometimes Zenodo's concept DOI. The files are under the version's own record id (for example 23624117 resolves to version 23691325, and 23936152 to 23936153), which is what `https://zenodo.org/api/records/<id>` returns in `id`.
- de Messieres' deposit (zenodo.23176213) now holds only the (5,7) graph on 5894 vertices, so his (7,4) 684 wasn't available from its latest version. Graphs above 45,000 vertices and the Cayley parameter files (`.json`) weren't tried.

## Rajiv's deposited graphs imported (2026-12-01)

An AI agent (Claude) converted nine graphs from five of Rajiv's Zenodo deposits (zenodo.22907863, 22928337, 23052995, 23057003 and 23788455; all CC BY 4.0) to sparse6, keeping the vertex numbering. Each deposit has a `data-and-verification.zip` holding the graphs as edge lists (`graph_*.edges` or `.edges.xz`) or as adjacency lists with line i giving the neighbours of vertex i (`.adj` or `.adj.xz`). Each graph was checked for maximum degree and for diameter at most k, and also that its diameter isn't at most k - 1. The deposits' own verifiers weren't run.

- All nine match the current record: (7,7) 56952, (10,5) 33397, (17,3) 2210, (17,4) 19121, (18,4) 23956, (19,3) 2783, (19,4) 25050, (20,3) 2796 and (20,4) 40000.
- The zips hold 20 other graphs of at most 60,000 vertices, which weren't converted: 17 are below the current record, and (5,4) 252, (6,4) 441 and (16,2) 216 are already certified here.
- Not tried: the 20 graphs above 60,000 vertices that come as files, the smallest being (14,5) 61887, and the Cayley graphs of metacyclic groups given only by parameters (`witnesses/mc_*.json`), which include the records at diameters 7 to 10 for degrees 17 to 19 and at diameters 8 to 10 for degree 20. Rajiv's deposit of August 2026 (zenodo.22073603), the source of (20,5) 450000, wasn't downloaded.
- Later the same day, the 17 graphs below the record were compared with the best certified lower bounds. Only (12,5) 38167 beats one, the 4000 of a metacyclic Cayley graph; the other 16 are at or below a bound certified since: (5,6) 2794, (5,7) 5824, (6,3) 119, (7,3) 170, (8,5) 5334, (8,6) 39792, (10,4) 2556, (11,5) 35203, (13,4) 6611, (13,5) 44232, (14,3) 1088 and 1201, (14,4) 8288, (15,3) 1539, (15,4) 11780 and (20,4) 35328. The 10-5 zip also has `graph_d10k5_n33397_regular.edges.xz`, a second (10,5) graph on 33397 vertices.
- Instead of 38167, (12,5) is certified at 41699, from Rajiv's later deposit zenodo.23056128 (`graph_d12k5_n41699.edges.xz`). As sparse6 with its own numbering it's 501 kB even with xz, over the size limit, so its vertices were renumbered in breadth-first order from vertex 0 (neighbours in increasing order), which brings it to 461 kB. Checked for maximum degree 12 and diameter exactly 5, in about 18 s. The same deposit's (11,5) 36563 and (13,5) 50750 are below the certified 37631 and 88452.

## Cayley witnesses for the metacyclic records (2026-12-03)

At diameters 7 to 10, 58 of the 72 constants were certified at exactly 4000 vertices, the cap of the old random search, including all 19 that Taghiyev's deposit covers, while the records themselves run to billions. The gap was the witness formats, not the mathematics: a sparse6 file for a graph of millions of vertices is far over the 500 kB limit, and the all-pairs BFS in `diameter_at_most` runs k rounds over all the edges for each batch of 512 source vertices, so its work grows with n². That put the ceiling at the 525,000 vertices of (20,5), the largest verified lower bound here, which needs a generator to stay inside the size limit at all. So `cayley-metacyclic` was added, a witness that gives the group and the connection set instead of the edges (see certificates/README.md).

The records are almost all Cayley graphs of metacyclic groups, and a Cayley graph is vertex-transitive, so every vertex has the same eccentricity and **one search from the identity settles the diameter**. The edges are never built; the numbering and the group law are in certificates/README.md.

Measured on Taghiyev's 19 graphs (doi:10.5281/zenodo.24121859), with the layer sizes checked against the `layers` field of its `graphs.json` every time:

| (d,k) | order | time | peak memory |
|---|---|---|---|
| (12,7) | 2,116,115 | 0.1 s | 0.10 GB |
| (10,8) | 4,526,349 | 0.2 s | 0.11 GB |
| (8,10) | 27,061,815 | 1.0 s | 0.16 GB |
| (10,10) | 266,149,831 | 11.8 s | 0.54 GB |
| (12,10) | 1,693,378,199 | 99.0 s | 1.94 GB |
| (16,9) | 2,345,664,957 | 144.9 s | 2.45 GB |
| (13,10) | 3,792,687,274 | 233.0 s | 4.09 GB |

Resident peak from `/usr/bin/time -l`, one process per graph, so the interpreter and numpy are in the figures: 1.08 bytes a vertex at the top of the range. They come from a laptop, so read the times as indicative and the memory as the firm number. `CAYLEY_CHUNK` sets the part that isn't the per-vertex array, and it trades against numpy call overhead rather than against the work: at `1 << 22`, (13,10) took 195.9 s and 5.13 GB and (15,9) 75.7 s against 93.2 s, while groups below 300M vertices ran the same either way. It is `1 << 19` because a witness has about an hour to be checked and the memory is what decides whether a group can be searched at all.

A bitset was measured rather than assumed. It needs three of them, for the visited set and the two frontiers, and the
frontier then has to be unpacked instead of found by scanning for a level, so it saves less than the array sizes suggest:

| vertices | one byte each | three bitsets |
|---|---|---|
| 19,230,227 | 0.8 s, 180 MiB | 1.3 s, 183 MiB |
| 179,451,819 | 8.1 s, 313 MiB | 12.8 s, 240 MiB |
| 266,149,831 | 11.6 s, 521 MiB | 18.8 s, 405 MiB |
| 1,693,378,199 | 95.5 s, 1853 MiB | 136.4 s, 1068 MiB |

Bits cost 1.4 to 1.6 times the time at every size, while the memory they save grows with n: nothing, a fifth, a fifth, 42%. A
micro-benchmark on uniformly random indices said bits were faster, which is wrong for this search, whose images aren't uniform.
The byte is kept because it is faster throughout, because storing the level in it is what removes the frontier array, and because
bit arithmetic is harder to review in a checker. At the top of the range that costs about 1.8 GB, which is the trade to revisit
if the limit needs raising.

Worth knowing for the next review:

- **The group law has two conventions in circulation.** Comellas' description pages give [x, y] × [u, v] = [(x+u) mod m, (y·a^u + v) mod n], which is the one the format fixes and the one Taghiyev's deposit uses; the search notes at the top of this file use the other, (a, b)(c, e) = (a + r^b c, b + e), which twists the other coordinate. Neither source warns about the other. Reading a witness under the wrong one is caught: of the 16 certificates here, 15 fail r^M = 1 (mod N) if the coordinates are swapped, and (12,8), which doesn't, fails the ranges allowed for r and for the elements. Multiplying on the other side is harmless, since a connection set closed under inverses makes g ↦ g⁻¹ an isomorphism between the two Cayley graphs.
- **This only reaches records that are Cayley graphs of a semidirect product of two cyclic groups, with published parameters.** Taghiyev's deposit gives them for all 19 of its graphs: it lists half the connection set in `gens` plus, for odd degree, a self-inverse generator in `inv`, and each set here was rebuilt from those and compared with the transcription. Of the 19, 16 were certified this way, all of them replacing a 4000; the other three, (14,10) 8,053,596,813, (15,10) 16,027,646,852 and (16,10) 29,980,608,233, are above `MAX_CAYLEY_VERTICES`, needing 8, 16 and 30 GB at a byte per element. That is a memory limit, not a limit of the format. Rajiv's and Bhakar's metacyclic graphs are the next ones this format can take. The two records it cannot reach at all, (12,7) 2,219,399 and (16,7) 15,234,375, are Yugeswardeenoo's; Comellas' description pages don't cover those two, but the entries of his they do cover are voltage lifts over other groups rather than Cayley graphs, one "constructed as a two-copy voltage lift over the semidirect product Z11 ⋊265 Z268". Algebraic, but a lift would need its own format, and what these two are has not been established here.
- The implementation was reconciled against the existing path: for metacyclic Cayley graphs small enough to list (1,550 to 4,100 vertices, 8 random instances in three groups), the edges were built explicitly, `diameter_at_most` gave the true diameter d, and the new search agreed, reporting eccentricity at most d but not at most d − 1.

## Rajiv's and Bhakar's metacyclic records converted (2026-12-03)

An AI agent (Claude) wrote 17 current records as `cayley-metacyclic` witnesses, each replacing a certified 4000:

- Rajiv's, from the `witnesses/mc_*.json` files in the `data-and-verification.zip` of three Zenodo deposits (zenodo.22928337, 23057003 and 23788455; CC BY 4.0): (19,5) 222972, (17,7) 20737440, (18,7) 29193120, (19,7) 41152320, (17,8) 282355100, (18,8) 455904533, (19,8) 682205312, (20,8) 1051819147 and (17,9) 3970800200.
- Bhakar's, from the `construction.json` files of his repository (f4t4nt/degree-diameter-graphs, commit 937a820): (7,9) 1332774, (8,8) 802890, (8,9) 4601361, (9,9) 13219318, (10,9) 34913494, (11,7) 1197748, (11,8) 9739368 and (15,7) 9758988.

**Both write the group the other way round from the format.** Rajiv has Z_m ⋊_t Z_q with (a1, b1)(a2, b2) = (a1 + t^b1 a2, b1 + b2) and the element (a, b) written as the integer a + m b. Bhakar has ⟨x, y | x^N = y^M = 1, y x y⁻¹ = x^r⟩ with x^i y^j numbered i + N j, so x^i y^j · x^a y^b = x^(i + r^j a) y^(j + b), which is the same rule with m = N, q = M, t = r. The format has [x, y][u, v] = [x + u, y r^u + v]. Reading (a, b) as τ^a σ^b and [x, y] as σ^x τ^y for the same two generators, the deposits have σ τ σ⁻¹ = τ^t and the format has σ⁻¹ τ σ = τ^r, so the conversion is

    M = q,  N = m,  r = t⁻¹ mod m,  (a, b) ↦ [b, a r^b mod m]

which is an isomorphism of groups, so the Cayley graph is the same. The script checks that this map respects the product on 2000 random pairs for each group, and that the search from the identity gives the same layer sizes before and after the conversion, in two separate implementations.

Other things worth knowing:

- Rajiv's `gens` is the whole connection set (d elements, closed under inverses). Bhakar's `connection_set` is half of it, with the involution included once when the degree is odd, so the inverses have to be added: the inverse of (a, b) is (−t^(−b) a, −b).
- Bhakar's `verification.txt` next to each construction has the layer sizes from the identity (`profile`). All eight matched.
- Rajiv's JSON files of October and September 30 state the encoding in an `encoding` field; those of September 24 (zenodo.22928337) don't. For (19,5), from that deposit, the graph built from the parameters under the same encoding was compared with the deposit's adjacency list `graph_d19_k5_n222972.adj.xz`: all 222972 lines have the same neighbours.
- Times for the search in the deposit's convention, on a laptop with 16 GB of memory: (17,9) on 3,970,800,200 vertices 414 s, with about 4 GB; (20,8) 107 s; (19,8) 65 s; 2 s or less for each of Bhakar's.
- Records above `MAX_CAYLEY_VERTICES` in the same files, so not certified: Rajiv's (18,9) 6645271633, (19,9) 10829019852, (20,9) 16669570133, (17,10) 50125320600, (18,10) 90017766839 and (19,10) 120461699776.
- Below the record but far above the certified 4000, and not done here: Bhakar's (6,10) 1394189, (7,8) 264440, (7,10) 6641680, (8,7) 139679, (9,8) 1961370, (9,10) 89543818, (10,7) 624690, (11,9) 81961120, (13,7) 3691038 and (13,8) 36275160, and Rajiv's (14,8) 65017283. The records for those constants are Yugeswardeenoo's. Rajiv's (14,5) 61887 is also above the certified 4000, but the certified (13,5) graph on 88452 vertices would be a better witness for (14,5).
- The deposits' and the repository's own verifiers weren't run.

## Five record graphs as sparse6, two after renumbering (2026-12-03)

The (12,5) certificate on 41699 vertices fits the size limit because its vertices were renumbered in breadth-first order. An AI agent (Claude) went through the records that come as explicit lists and weren't certified, with the same renumbering, and five fit:

| (d,k) | order | source file | xz of sparse6, original numbering | renumbered |
|---|---|---|---|---|
| (6,7) | 20400 | Gupta, edge list on the diameter 7 entry page of Comellas' table | not measured | 109920 |
| (6,8) | 80190 | Yugeswardeenoo, zenodo.24593415 | 543292 | 419108 |
| (7,4) | 684 | de Messieres, zenodo.23167440 | not measured | 3376 |
| (12,5) | 42352 | Yugeswardeenoo, zenodo.24150407 | 528456 | 495108 |
| (14,4) | 9720 | Bhakar, f4t4nt/degree-diameter-graphs at 937a820 | not measured | 110080 |

The order is the one a breadth-first search from vertex 0 visits the vertices in, taking neighbours in increasing order of their original number. Each graph was checked on its original numbering for maximum degree and diameter exactly k, and the renumbered sparse6 was decoded and compared with the original edge by edge. (12,5) 42352 was the one left out of the 2026-12-01 import for being 529 kB; it is now 496 kB with its YAML file, so it has little room to spare. (6,7), (7,4) and (14,4) would have fitted without renumbering and were only never converted.

- **(7,4) 684 is in version 3 of de Messieres' deposit only** (zenodo.23167440, `graph_7_4_n684.txt`). Each version of that deposit holds only the graphs it adds: version 4 (zenodo.23176213, the one `de-messieres-2026-10` cites) has the (5,7) graph alone, and version 5 the two (13,3) graphs. Zenodo lists all versions under the concept record 23113462.
- The (6,8) adjacency list has its vertices in no visible order: no block size dividing 80190 makes the neighbours of a block of consecutive vertices land in common blocks. So if the graph is a lift, its structure would have to be recovered from the graph itself, and it is certified as a plain list.
- Not tried: other roots or orders (reverse Cuthill-McKee, or ordering by orbits if the automorphism group were known), which might bring larger ones under the limit. Of the uncertified records known to have files, the next smallest is (14,5) 95790 (zenodo.24593415), which has up to 2.8 times the edges of (6,8).

## Three hexagon records as a generator plus changes (2026-12-06)

Yugeswardeenoo's records (9,6) 77418, (10,6) 137234 and (12,6) 364272 had certificates at 4000 only: as plain lists they are far over the size limit (348381 to 2185632 edges). His October deposit (zenodo.23691325) describes the 77418 graph and the earlier 137180 and 364032 as the split Cayley hexagons H(8), H(9) and H(11) with subdivided spread edges; the November deposit (zenodo.24478282) gives the 137234 and 364272 graphs as adjacency lists only, and they turned out to have the same form. The incidence graph of H(q) already has a generator here (`cage-10-12-upper-132860`, and H(11) in `cage-12-12-upper-354312`). An AI agent (Claude Fable 5.2, for himin397) rewrote each record as that generator plus a list of changes, 60, 100 and 246 kB of Python, and certified all three. They are the records, not new bounds.

| (d,k) | order | hexagon | subdivided incidences | edges between new vertices of different lines | generator runs | checker |
|---|---|---|---|---|---|---|
| (9,6) | 77418 | H(8), 74898 | 2520: 5 on each of 504 lines | 3780 | 20 s | 1 min |
| (10,6) | 137234 | H(9), 132860 | 4374: 6 on each of 729 lines | 6561 | 40 s | 3.5 min |
| (12,6) | 364272 | H(11), 354312 | 9960: 8 on each of 720 lines and 7 on each of 600 | 17040 | 2 min | 20 min |
| (14,6) | 825086 | H(13), 804468 | 20618: 10 on each of 845 lines and 9 on each of 1352 | 37011 | 2 min | 77 min |

(14,6) 825086, from the same November deposit, has the same form and was added the same day as an attested certificate: this family's checker passes it, but in 77 minutes, over the hour allowed for checking here. Its generator is 326 kB, with the changes written in base 36 to stay within the size limit.

How the changes were recovered from an adjacency list, with no use of how the graph was found:

- The hexagon has girth 12, so the vertices that lie in triangles are exactly the new vertices and the lines with subdivided incidences. A new vertex has one neighbour outside triangles, its point, and one neighbour among those lines, its line. Putting the edge from the line to the point back and deleting the new vertices leaves a (q+1)-regular bipartite graph on the hexagon's number of vertices.
- An isomorphism from the generated H(q) to that graph is needed, to write the changes in the generator's numbering. Colour refinement with one vertex fixed at a time didn't work: fixing a vertex only splits the others by distance, and the search branched without end. What worked uses the fact that two vertices at distance at most 5 are joined by one shortest path: once a map is known on two such vertices it is known on the path between them. Start from a 12-cycle through a line in each graph (two shortest paths from a vertex to two neighbours of an opposite vertex), map one to the other, and close under shortest paths. The 12-cycle alone is closed. Adding one more neighbour of a vertex of the cycle, and then a neighbour of the vertex five steps along, with any image for the first and each candidate image tried for the second, gives a closure of 126 vertices for q = 8 and 728 for q = 9, the subhexagons over GF(2) and GF(3), and everything for q = 11 and 13. For q = 8 and 9 one more vertex outside the subhexagon, again with each candidate image tried, gives everything. Each map found was then checked on every edge. This took 4, 5 and 2 tries and 1 to 4 minutes in plain Python (2 tries and 13 minutes for q = 13).
- The generator's output was decoded and compared, under the map, with the deposited graph: the edge sets are equal for all four. For (9,6) both the file on Comellas' site and the one in zenodo.23691325 were compared.

Not done:

- A faster diameter check would let (14,6) be verified, not just attested: the checker's time grows as n^2 d k.
- (11,6), (13,6), (15,6) and (16,6) are described as Rajiv's graphs with vertices added, themselves compounds of several copies of a hexagon's incidence graph. The same idea might apply with a longer list of changes; it wasn't tried.
