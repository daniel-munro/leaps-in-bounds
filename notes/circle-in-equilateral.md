# Packing unit circles in an equilateral triangle

## Rounding witnesses

- At 42 decimal places, rounding the original centers to nearest leaves 9, 13 and 16 overlapping pairs for the orientations used for 16, 18 and 19 disks respectively, and increasing the side alone cannot fix a pair. First dilate all centers and the triangle about the origin by 1 + 10⁻⁴⁰, then round.
- For 18 disks, the near-wall gap at site 1 in Graham and Lubachevsky's Fig. 2.2 matters. Treating it as a contact changes the equations.

## Where the lower-bound methods stop

- **Seventeen disks:** three of the arrangements have the same side, and in one of them a center can move. A local argument for it has to leave that center out.
- **Cutting boxes in integer coordinates** (13 and 17 disks): cuts that exclude one box against another close nearly all cases, but not those near an optimal arrangement (6 of 123 leaves for 13 disks, 3 terminal boxes for 17). Those need a separate local argument from the contacts.
- **Cycles of cells** (9, 14, 20 and 27 disks): plain cycles eliminate only 96 of the 120 pairs of empty cells for 14 disks, so cycles have to be allowed to turn past a cell. For 20 disks that leaves 531 of the 53,130 choices, which need a stronger separation test. For 27 disks there are 94,143,280 choices, too many to test separately: record which occupied sets are impossible, and branch on a cell that must be omitted. All the arithmetic proofs together don't fit in memory at once, so they're split into batches.
- The proofs for 11 and 13 disks only rule out a strictly smaller triangle. They say nothing about which arrangements attain the optimum.
