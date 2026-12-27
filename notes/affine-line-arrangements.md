# Arrangements of lines in the affine plane

See also the notes on [general position](affine-line-arrangements-general-position.md).

## Generators

- **Rounding** to small integers works for arrangements in general position, but not for degenerate ones, since it breaks the concurrencies. Extending by lines through vertices makes coefficients grow quickly (to 20 digits for 6 lines), so random lines through points of a small grid are the better source of degenerate types.
- **Rare types are what's hard here too.** The grid search found 34594 of the 37830 types of 7 lines and then only a few hundred new ones per round. Extending each arrangement of 6 lines by a line in every face of its dual arrangement gave 37821, and marking a different line as the line at infinity gave the last 9. Deleting a random line and adding one back found only 4 of those.
- **Checking arrangements not in general position costs far more**: about 4 ms for 8 lines and 15 ms for 12, against 0.2 to 0.55 ms in general position, and roughly 15 GB of memory per million before the checker read its input as a stream.

## Ceilings

A witness can't have more arrangements than there are types, and it needs integer equations.

- **Eight lines:** 4,132,609 types of real lines, of which 4,132,604 have integer equations. This is a count from published classifications, not a published value. Finschi and Fukuda give 4,134,939 abstract rank-three types. The 274 nonrealizable projective types among them ([Fukuda, Miyata and Moriyama, Theorem 1.1](https://arxiv.org/abs/1204.0645)) account for 2,331 choices of the line at infinity, and the all-parallel arrangement adds one. Perles' configuration is the only realizable projective type that needs irrational coordinates, and accounts for the other five.
- **Nine to twelve lines:** one contributor's calculations, not published or checked here, put the number of types of real lines in these ranges ([calculations for nine lines and the lower ends](https://github.com/seshat1789/leaps-in-bounds/tree/b480b3b9d522192f7584f6bc0fdf4d635a214a1f/research/affine-lines/three-support-lift), [upper ends for ten to twelve](https://github.com/seshat1789/leaps-in-bounds/tree/df7bf80cb3fe49cc9fce881257bcb9e36d95cf3c/research/affine-lines/symmetry-upper)):

| Affine lines | Lower | Upper |
|---:|---:|---:|
| 9 | 898,153,480 | 946,108,464 |
| 10 | 237,349,552,730 | 568,332,005,689 |
| 11 | 88,117,458,850,994 | 6,081,995,082,275,802 |
| 12 | 40,431,439,934,885,449 | 1,184,208,813,531,871,183,724 |

For nine lines with integer equations the range is 898,151,602 to 946,106,586. Exactly 1,878 types of nine real lines have no integer equations, from 198 projective types ([proof](https://github.com/seshat1789/leaps-in-bounds/tree/95368f51cb6ec7b829e4e72f298b056bae47cd4b/research/affine-lines/rational-density)).
- **Pitfall:** the family counts combinatorial types, not classes up to rigid isotopy, which would need information about realization spaces.
