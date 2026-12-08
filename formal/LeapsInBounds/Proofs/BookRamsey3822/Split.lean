module

public import LeapsInBounds.Proofs.BookRamsey3822.Cell

/-! # R(B_3, B_8) <= 22: every admissible histogram is closed by layer A or listed for layer B

The enumeration is cut into 363 kernel computations of bounded size. Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey3822
open LeapsInBounds.Proofs.BookRamseyGen

set_option maxRecDepth 100000

/-- The enumeration below a prefix: `i` degrees fixed, `left` vertices and `spent` of the budget used. -/
abbrev E (i left spent : ℕ) (pre : List ℕ) : Prop := allE bud leaf (cms.drop i) left spent pre = true

theorem c7 : E 7 22 0 [0,0,0,0,0,0,0] := by decide +kernel
theorem c8 : E 7 21 1 [1,0,0,0,0,0,0] := by decide +kernel
theorem c9 : E 7 20 2 [2,0,0,0,0,0,0] := by decide +kernel
theorem c10 : E 7 19 3 [3,0,0,0,0,0,0] := by decide +kernel
theorem c11 : E 7 18 4 [4,0,0,0,0,0,0] := by decide +kernel
theorem c12 : E 7 17 5 [5,0,0,0,0,0,0] := by decide +kernel
theorem c13 : E 7 16 6 [6,0,0,0,0,0,0] := by decide +kernel
theorem c14 : E 7 15 7 [7,0,0,0,0,0,0] := by decide +kernel
theorem c15 : E 7 14 8 [8,0,0,0,0,0,0] := by decide +kernel
theorem c16 : E 7 13 9 [9,0,0,0,0,0,0] := by decide +kernel
theorem c17 : E 7 12 10 [10,0,0,0,0,0,0] := by decide +kernel
theorem c18 : E 7 11 11 [11,0,0,0,0,0,0] := by decide +kernel
theorem c19 : E 7 10 12 [12,0,0,0,0,0,0] := by decide +kernel
theorem c20 : E 7 9 13 [13,0,0,0,0,0,0] := by decide +kernel
theorem c21 : E 7 8 14 [14,0,0,0,0,0,0] := by decide +kernel
theorem c22 : E 7 7 15 [15,0,0,0,0,0,0] := by decide +kernel
theorem c23 : E 7 6 16 [16,0,0,0,0,0,0] := by decide +kernel
theorem c24 : E 7 5 17 [17,0,0,0,0,0,0] := by decide +kernel
theorem c25 : E 7 4 18 [18,0,0,0,0,0,0] := by decide +kernel
theorem c26 : E 7 3 19 [19,0,0,0,0,0,0] := by decide +kernel
theorem c27 : E 7 2 20 [20,0,0,0,0,0,0] := by decide +kernel
theorem c28 : E 7 1 21 [21,0,0,0,0,0,0] := by decide +kernel
theorem c29 : E 7 0 22 [22,0,0,0,0,0,0] := by decide +kernel
theorem c6 : E 6 22 0 [0,0,0,0,0,0] := by
  refine allE_cons (c := 1) (m := 0) (rest := cms.drop 7) ?_
  intro k hk hb
  interval_cases k
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
theorem c31 : E 7 21 8 [0,1,0,0,0,0,0] := by decide +kernel
theorem c32 : E 7 20 9 [1,1,0,0,0,0,0] := by decide +kernel
theorem c33 : E 7 19 10 [2,1,0,0,0,0,0] := by decide +kernel
theorem c34 : E 7 18 11 [3,1,0,0,0,0,0] := by decide +kernel
theorem c35 : E 7 17 12 [4,1,0,0,0,0,0] := by decide +kernel
theorem c36 : E 7 16 13 [5,1,0,0,0,0,0] := by decide +kernel
theorem c37 : E 7 15 14 [6,1,0,0,0,0,0] := by decide +kernel
theorem c38 : E 7 14 15 [7,1,0,0,0,0,0] := by decide +kernel
theorem c39 : E 7 13 16 [8,1,0,0,0,0,0] := by decide +kernel
theorem c40 : E 7 12 17 [9,1,0,0,0,0,0] := by decide +kernel
theorem c41 : E 7 11 18 [10,1,0,0,0,0,0] := by decide +kernel
theorem c42 : E 7 10 19 [11,1,0,0,0,0,0] := by decide +kernel
theorem c43 : E 7 9 20 [12,1,0,0,0,0,0] := by decide +kernel
theorem c44 : E 7 8 21 [13,1,0,0,0,0,0] := by decide +kernel
theorem c45 : E 7 7 22 [14,1,0,0,0,0,0] := by decide +kernel
theorem c46 : E 7 6 23 [15,1,0,0,0,0,0] := by decide +kernel
theorem c47 : E 7 5 24 [16,1,0,0,0,0,0] := by decide +kernel
theorem c48 : E 7 4 25 [17,1,0,0,0,0,0] := by decide +kernel
theorem c49 : E 7 3 26 [18,1,0,0,0,0,0] := by decide +kernel
theorem c50 : E 7 2 27 [19,1,0,0,0,0,0] := by decide +kernel
theorem c51 : E 7 1 28 [20,1,0,0,0,0,0] := by decide +kernel
theorem c52 : E 7 0 29 [21,1,0,0,0,0,0] := by decide +kernel
theorem c30 : E 6 21 8 [1,0,0,0,0,0] := by
  refine allE_cons (c := 1) (m := 0) (rest := cms.drop 7) ?_
  intro k hk hb
  interval_cases k
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
theorem c54 : E 7 20 16 [0,2,0,0,0,0,0] := by decide +kernel
theorem c55 : E 7 19 17 [1,2,0,0,0,0,0] := by decide +kernel
theorem c56 : E 7 18 18 [2,2,0,0,0,0,0] := by decide +kernel
theorem c57 : E 7 17 19 [3,2,0,0,0,0,0] := by decide +kernel
theorem c58 : E 7 16 20 [4,2,0,0,0,0,0] := by decide +kernel
theorem c59 : E 7 15 21 [5,2,0,0,0,0,0] := by decide +kernel
theorem c60 : E 7 14 22 [6,2,0,0,0,0,0] := by decide +kernel
theorem c61 : E 7 13 23 [7,2,0,0,0,0,0] := by decide +kernel
theorem c62 : E 7 12 24 [8,2,0,0,0,0,0] := by decide +kernel
theorem c63 : E 7 11 25 [9,2,0,0,0,0,0] := by decide +kernel
theorem c64 : E 7 10 26 [10,2,0,0,0,0,0] := by decide +kernel
theorem c65 : E 7 9 27 [11,2,0,0,0,0,0] := by decide +kernel
theorem c66 : E 7 8 28 [12,2,0,0,0,0,0] := by decide +kernel
theorem c67 : E 7 7 29 [13,2,0,0,0,0,0] := by decide +kernel
theorem c68 : E 7 6 30 [14,2,0,0,0,0,0] := by decide +kernel
theorem c69 : E 7 5 31 [15,2,0,0,0,0,0] := by decide +kernel
theorem c70 : E 7 4 32 [16,2,0,0,0,0,0] := by decide +kernel
theorem c71 : E 7 3 33 [17,2,0,0,0,0,0] := by decide +kernel
theorem c72 : E 7 2 34 [18,2,0,0,0,0,0] := by decide +kernel
theorem c73 : E 7 1 35 [19,2,0,0,0,0,0] := by decide +kernel
theorem c74 : E 7 0 36 [20,2,0,0,0,0,0] := by decide +kernel
theorem c53 : E 6 20 16 [2,0,0,0,0,0] := by
  refine allE_cons (c := 1) (m := 0) (rest := cms.drop 7) ?_
  intro k hk hb
  interval_cases k
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
theorem c76 : E 7 19 24 [0,3,0,0,0,0,0] := by decide +kernel
theorem c77 : E 7 18 25 [1,3,0,0,0,0,0] := by decide +kernel
theorem c78 : E 7 17 26 [2,3,0,0,0,0,0] := by decide +kernel
theorem c79 : E 7 16 27 [3,3,0,0,0,0,0] := by decide +kernel
theorem c80 : E 7 15 28 [4,3,0,0,0,0,0] := by decide +kernel
theorem c81 : E 7 14 29 [5,3,0,0,0,0,0] := by decide +kernel
theorem c82 : E 7 13 30 [6,3,0,0,0,0,0] := by decide +kernel
theorem c83 : E 7 12 31 [7,3,0,0,0,0,0] := by decide +kernel
theorem c84 : E 7 11 32 [8,3,0,0,0,0,0] := by decide +kernel
theorem c85 : E 7 10 33 [9,3,0,0,0,0,0] := by decide +kernel
theorem c86 : E 7 9 34 [10,3,0,0,0,0,0] := by decide +kernel
theorem c87 : E 7 8 35 [11,3,0,0,0,0,0] := by decide +kernel
theorem c88 : E 7 7 36 [12,3,0,0,0,0,0] := by decide +kernel
theorem c89 : E 7 6 37 [13,3,0,0,0,0,0] := by decide +kernel
theorem c90 : E 7 5 38 [14,3,0,0,0,0,0] := by decide +kernel
theorem c91 : E 7 4 39 [15,3,0,0,0,0,0] := by decide +kernel
theorem c92 : E 7 3 40 [16,3,0,0,0,0,0] := by decide +kernel
theorem c93 : E 7 2 41 [17,3,0,0,0,0,0] := by decide +kernel
theorem c94 : E 7 1 42 [18,3,0,0,0,0,0] := by decide +kernel
theorem c95 : E 7 0 43 [19,3,0,0,0,0,0] := by decide +kernel
theorem c75 : E 6 19 24 [3,0,0,0,0,0] := by
  refine allE_cons (c := 1) (m := 0) (rest := cms.drop 7) ?_
  intro k hk hb
  interval_cases k
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89
  · exact c90
  · exact c91
  · exact c92
  · exact c93
  · exact c94
  · exact c95
theorem c97 : E 7 18 32 [0,4,0,0,0,0,0] := by decide +kernel
theorem c98 : E 7 17 33 [1,4,0,0,0,0,0] := by decide +kernel
theorem c99 : E 7 16 34 [2,4,0,0,0,0,0] := by decide +kernel
theorem c100 : E 7 15 35 [3,4,0,0,0,0,0] := by decide +kernel
theorem c101 : E 7 14 36 [4,4,0,0,0,0,0] := by decide +kernel
theorem c102 : E 7 13 37 [5,4,0,0,0,0,0] := by decide +kernel
theorem c103 : E 7 12 38 [6,4,0,0,0,0,0] := by decide +kernel
theorem c104 : E 7 11 39 [7,4,0,0,0,0,0] := by decide +kernel
theorem c105 : E 7 10 40 [8,4,0,0,0,0,0] := by decide +kernel
theorem c106 : E 7 9 41 [9,4,0,0,0,0,0] := by decide +kernel
theorem c107 : E 7 8 42 [10,4,0,0,0,0,0] := by decide +kernel
theorem c108 : E 7 7 43 [11,4,0,0,0,0,0] := by decide +kernel
theorem c109 : E 7 6 44 [12,4,0,0,0,0,0] := by decide +kernel
theorem c110 : E 7 5 45 [13,4,0,0,0,0,0] := by decide +kernel
theorem c111 : E 7 4 46 [14,4,0,0,0,0,0] := by decide +kernel
theorem c112 : E 7 3 47 [15,4,0,0,0,0,0] := by decide +kernel
theorem c113 : E 7 2 48 [16,4,0,0,0,0,0] := by decide +kernel
theorem c114 : E 7 1 49 [17,4,0,0,0,0,0] := by decide +kernel
theorem c115 : E 7 0 50 [18,4,0,0,0,0,0] := by decide +kernel
theorem c96 : E 6 18 32 [4,0,0,0,0,0] := by
  refine allE_cons (c := 1) (m := 0) (rest := cms.drop 7) ?_
  intro k hk hb
  interval_cases k
  · exact c97
  · exact c98
  · exact c99
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
  · exact c112
  · exact c113
  · exact c114
  · exact c115
theorem c116 : E 6 17 40 [5,0,0,0,0,0] := by decide +kernel
theorem c117 : E 6 16 48 [6,0,0,0,0,0] := by decide +kernel
theorem c118 : E 6 15 56 [7,0,0,0,0,0] := by decide +kernel
theorem c119 : E 6 14 64 [8,0,0,0,0,0] := by decide +kernel
theorem c120 : E 6 13 72 [9,0,0,0,0,0] := by decide +kernel
theorem c121 : E 6 12 80 [10,0,0,0,0,0] := by decide +kernel
theorem c122 : E 6 11 88 [11,0,0,0,0,0] := by decide +kernel
theorem c123 : E 6 10 96 [12,0,0,0,0,0] := by decide +kernel
theorem c124 : E 6 9 104 [13,0,0,0,0,0] := by decide +kernel
theorem c125 : E 6 8 112 [14,0,0,0,0,0] := by decide +kernel
theorem c126 : E 6 7 120 [15,0,0,0,0,0] := by decide +kernel
theorem c127 : E 6 6 128 [16,0,0,0,0,0] := by decide +kernel
theorem c128 : E 6 5 136 [17,0,0,0,0,0] := by decide +kernel
theorem c129 : E 6 4 144 [18,0,0,0,0,0] := by decide +kernel
theorem c130 : E 6 3 152 [19,0,0,0,0,0] := by decide +kernel
theorem c5 : E 5 22 0 [0,0,0,0,0] := by
  refine allE_cons (c := 8) (m := 0) (rest := cms.drop 6) ?_
  intro k hk hb
  interval_cases k
  · exact c6
  · exact c30
  · exact c53
  · exact c75
  · exact c96
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122
  · exact c123
  · exact c124
  · exact c125
  · exact c126
  · exact c127
  · exact c128
  · exact c129
  · exact c130
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c133 : E 7 21 21 [0,0,1,0,0,0,0] := by decide +kernel
theorem c134 : E 7 20 22 [1,0,1,0,0,0,0] := by decide +kernel
theorem c135 : E 7 19 23 [2,0,1,0,0,0,0] := by decide +kernel
theorem c136 : E 7 18 24 [3,0,1,0,0,0,0] := by decide +kernel
theorem c137 : E 7 17 25 [4,0,1,0,0,0,0] := by decide +kernel
theorem c138 : E 7 16 26 [5,0,1,0,0,0,0] := by decide +kernel
theorem c139 : E 7 15 27 [6,0,1,0,0,0,0] := by decide +kernel
theorem c140 : E 7 14 28 [7,0,1,0,0,0,0] := by decide +kernel
theorem c141 : E 7 13 29 [8,0,1,0,0,0,0] := by decide +kernel
theorem c142 : E 7 12 30 [9,0,1,0,0,0,0] := by decide +kernel
theorem c143 : E 7 11 31 [10,0,1,0,0,0,0] := by decide +kernel
theorem c144 : E 7 10 32 [11,0,1,0,0,0,0] := by decide +kernel
theorem c145 : E 7 9 33 [12,0,1,0,0,0,0] := by decide +kernel
theorem c146 : E 7 8 34 [13,0,1,0,0,0,0] := by decide +kernel
theorem c147 : E 7 7 35 [14,0,1,0,0,0,0] := by decide +kernel
theorem c148 : E 7 6 36 [15,0,1,0,0,0,0] := by decide +kernel
theorem c149 : E 7 5 37 [16,0,1,0,0,0,0] := by decide +kernel
theorem c150 : E 7 4 38 [17,0,1,0,0,0,0] := by decide +kernel
theorem c151 : E 7 3 39 [18,0,1,0,0,0,0] := by decide +kernel
theorem c152 : E 7 2 40 [19,0,1,0,0,0,0] := by decide +kernel
theorem c153 : E 7 1 41 [20,0,1,0,0,0,0] := by decide +kernel
theorem c154 : E 7 0 42 [21,0,1,0,0,0,0] := by decide +kernel
theorem c132 : E 6 21 21 [0,1,0,0,0,0] := by
  refine allE_cons (c := 1) (m := 0) (rest := cms.drop 7) ?_
  intro k hk hb
  interval_cases k
  · exact c133
  · exact c134
  · exact c135
  · exact c136
  · exact c137
  · exact c138
  · exact c139
  · exact c140
  · exact c141
  · exact c142
  · exact c143
  · exact c144
  · exact c145
  · exact c146
  · exact c147
  · exact c148
  · exact c149
  · exact c150
  · exact c151
  · exact c152
  · exact c153
  · exact c154
theorem c156 : E 7 20 29 [0,1,1,0,0,0,0] := by decide +kernel
theorem c157 : E 7 19 30 [1,1,1,0,0,0,0] := by decide +kernel
theorem c158 : E 7 18 31 [2,1,1,0,0,0,0] := by decide +kernel
theorem c159 : E 7 17 32 [3,1,1,0,0,0,0] := by decide +kernel
theorem c160 : E 7 16 33 [4,1,1,0,0,0,0] := by decide +kernel
theorem c161 : E 7 15 34 [5,1,1,0,0,0,0] := by decide +kernel
theorem c162 : E 7 14 35 [6,1,1,0,0,0,0] := by decide +kernel
theorem c163 : E 7 13 36 [7,1,1,0,0,0,0] := by decide +kernel
theorem c164 : E 7 12 37 [8,1,1,0,0,0,0] := by decide +kernel
theorem c165 : E 7 11 38 [9,1,1,0,0,0,0] := by decide +kernel
theorem c166 : E 7 10 39 [10,1,1,0,0,0,0] := by decide +kernel
theorem c167 : E 7 9 40 [11,1,1,0,0,0,0] := by decide +kernel
theorem c168 : E 7 8 41 [12,1,1,0,0,0,0] := by decide +kernel
theorem c169 : E 7 7 42 [13,1,1,0,0,0,0] := by decide +kernel
theorem c170 : E 7 6 43 [14,1,1,0,0,0,0] := by decide +kernel
theorem c171 : E 7 5 44 [15,1,1,0,0,0,0] := by decide +kernel
theorem c172 : E 7 4 45 [16,1,1,0,0,0,0] := by decide +kernel
theorem c173 : E 7 3 46 [17,1,1,0,0,0,0] := by decide +kernel
theorem c174 : E 7 2 47 [18,1,1,0,0,0,0] := by decide +kernel
theorem c175 : E 7 1 48 [19,1,1,0,0,0,0] := by decide +kernel
theorem c176 : E 7 0 49 [20,1,1,0,0,0,0] := by decide +kernel
theorem c155 : E 6 20 29 [1,1,0,0,0,0] := by
  refine allE_cons (c := 1) (m := 0) (rest := cms.drop 7) ?_
  intro k hk hb
  interval_cases k
  · exact c156
  · exact c157
  · exact c158
  · exact c159
  · exact c160
  · exact c161
  · exact c162
  · exact c163
  · exact c164
  · exact c165
  · exact c166
  · exact c167
  · exact c168
  · exact c169
  · exact c170
  · exact c171
  · exact c172
  · exact c173
  · exact c174
  · exact c175
  · exact c176
theorem c178 : E 7 19 37 [0,2,1,0,0,0,0] := by decide +kernel
theorem c179 : E 7 18 38 [1,2,1,0,0,0,0] := by decide +kernel
theorem c180 : E 7 17 39 [2,2,1,0,0,0,0] := by decide +kernel
theorem c181 : E 7 16 40 [3,2,1,0,0,0,0] := by decide +kernel
theorem c182 : E 7 15 41 [4,2,1,0,0,0,0] := by decide +kernel
theorem c183 : E 7 14 42 [5,2,1,0,0,0,0] := by decide +kernel
theorem c184 : E 7 13 43 [6,2,1,0,0,0,0] := by decide +kernel
theorem c185 : E 7 12 44 [7,2,1,0,0,0,0] := by decide +kernel
theorem c186 : E 7 11 45 [8,2,1,0,0,0,0] := by decide +kernel
theorem c187 : E 7 10 46 [9,2,1,0,0,0,0] := by decide +kernel
theorem c188 : E 7 9 47 [10,2,1,0,0,0,0] := by decide +kernel
theorem c189 : E 7 8 48 [11,2,1,0,0,0,0] := by decide +kernel
theorem c190 : E 7 7 49 [12,2,1,0,0,0,0] := by decide +kernel
theorem c191 : E 7 6 50 [13,2,1,0,0,0,0] := by decide +kernel
theorem c192 : E 7 5 51 [14,2,1,0,0,0,0] := by decide +kernel
theorem c193 : E 7 4 52 [15,2,1,0,0,0,0] := by decide +kernel
theorem c194 : E 7 3 53 [16,2,1,0,0,0,0] := by decide +kernel
theorem c195 : E 7 2 54 [17,2,1,0,0,0,0] := by decide +kernel
theorem c196 : E 7 1 55 [18,2,1,0,0,0,0] := by decide +kernel
theorem c197 : E 7 0 56 [19,2,1,0,0,0,0] := by decide +kernel
theorem c177 : E 6 19 37 [2,1,0,0,0,0] := by
  refine allE_cons (c := 1) (m := 0) (rest := cms.drop 7) ?_
  intro k hk hb
  interval_cases k
  · exact c178
  · exact c179
  · exact c180
  · exact c181
  · exact c182
  · exact c183
  · exact c184
  · exact c185
  · exact c186
  · exact c187
  · exact c188
  · exact c189
  · exact c190
  · exact c191
  · exact c192
  · exact c193
  · exact c194
  · exact c195
  · exact c196
  · exact c197
theorem c198 : E 6 18 45 [3,1,0,0,0,0] := by decide +kernel
theorem c199 : E 6 17 53 [4,1,0,0,0,0] := by decide +kernel
theorem c200 : E 6 16 61 [5,1,0,0,0,0] := by decide +kernel
theorem c201 : E 6 15 69 [6,1,0,0,0,0] := by decide +kernel
theorem c202 : E 6 14 77 [7,1,0,0,0,0] := by decide +kernel
theorem c203 : E 6 13 85 [8,1,0,0,0,0] := by decide +kernel
theorem c204 : E 6 12 93 [9,1,0,0,0,0] := by decide +kernel
theorem c205 : E 6 11 101 [10,1,0,0,0,0] := by decide +kernel
theorem c206 : E 6 10 109 [11,1,0,0,0,0] := by decide +kernel
theorem c207 : E 6 9 117 [12,1,0,0,0,0] := by decide +kernel
theorem c208 : E 6 8 125 [13,1,0,0,0,0] := by decide +kernel
theorem c209 : E 6 7 133 [14,1,0,0,0,0] := by decide +kernel
theorem c210 : E 6 6 141 [15,1,0,0,0,0] := by decide +kernel
theorem c211 : E 6 5 149 [16,1,0,0,0,0] := by decide +kernel
theorem c131 : E 5 21 21 [1,0,0,0,0] := by
  refine allE_cons (c := 8) (m := 0) (rest := cms.drop 6) ?_
  intro k hk hb
  interval_cases k
  · exact c132
  · exact c155
  · exact c177
  · exact c198
  · exact c199
  · exact c200
  · exact c201
  · exact c202
  · exact c203
  · exact c204
  · exact c205
  · exact c206
  · exact c207
  · exact c208
  · exact c209
  · exact c210
  · exact c211
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c214 : E 7 20 42 [0,0,2,0,0,0,0] := by decide +kernel
theorem c215 : E 7 19 43 [1,0,2,0,0,0,0] := by decide +kernel
theorem c216 : E 7 18 44 [2,0,2,0,0,0,0] := by decide +kernel
theorem c217 : E 7 17 45 [3,0,2,0,0,0,0] := by decide +kernel
theorem c218 : E 7 16 46 [4,0,2,0,0,0,0] := by decide +kernel
theorem c219 : E 7 15 47 [5,0,2,0,0,0,0] := by decide +kernel
theorem c220 : E 7 14 48 [6,0,2,0,0,0,0] := by decide +kernel
theorem c221 : E 7 13 49 [7,0,2,0,0,0,0] := by decide +kernel
theorem c222 : E 7 12 50 [8,0,2,0,0,0,0] := by decide +kernel
theorem c223 : E 7 11 51 [9,0,2,0,0,0,0] := by decide +kernel
theorem c224 : E 7 10 52 [10,0,2,0,0,0,0] := by decide +kernel
theorem c225 : E 7 9 53 [11,0,2,0,0,0,0] := by decide +kernel
theorem c226 : E 7 8 54 [12,0,2,0,0,0,0] := by decide +kernel
theorem c227 : E 7 7 55 [13,0,2,0,0,0,0] := by decide +kernel
theorem c228 : E 7 6 56 [14,0,2,0,0,0,0] := by decide +kernel
theorem c229 : E 7 5 57 [15,0,2,0,0,0,0] := by decide +kernel
theorem c230 : E 7 4 58 [16,0,2,0,0,0,0] := by decide +kernel
theorem c231 : E 7 3 59 [17,0,2,0,0,0,0] := by decide +kernel
theorem c232 : E 7 2 60 [18,0,2,0,0,0,0] := by decide +kernel
theorem c233 : E 7 1 61 [19,0,2,0,0,0,0] := by decide +kernel
theorem c234 : E 7 0 62 [20,0,2,0,0,0,0] := by decide +kernel
theorem c213 : E 6 20 42 [0,2,0,0,0,0] := by
  refine allE_cons (c := 1) (m := 0) (rest := cms.drop 7) ?_
  intro k hk hb
  interval_cases k
  · exact c214
  · exact c215
  · exact c216
  · exact c217
  · exact c218
  · exact c219
  · exact c220
  · exact c221
  · exact c222
  · exact c223
  · exact c224
  · exact c225
  · exact c226
  · exact c227
  · exact c228
  · exact c229
  · exact c230
  · exact c231
  · exact c232
  · exact c233
  · exact c234
theorem c235 : E 6 19 50 [1,2,0,0,0,0] := by decide +kernel
theorem c236 : E 6 18 58 [2,2,0,0,0,0] := by decide +kernel
theorem c237 : E 6 17 66 [3,2,0,0,0,0] := by decide +kernel
theorem c238 : E 6 16 74 [4,2,0,0,0,0] := by decide +kernel
theorem c239 : E 6 15 82 [5,2,0,0,0,0] := by decide +kernel
theorem c240 : E 6 14 90 [6,2,0,0,0,0] := by decide +kernel
theorem c241 : E 6 13 98 [7,2,0,0,0,0] := by decide +kernel
theorem c242 : E 6 12 106 [8,2,0,0,0,0] := by decide +kernel
theorem c243 : E 6 11 114 [9,2,0,0,0,0] := by decide +kernel
theorem c244 : E 6 10 122 [10,2,0,0,0,0] := by decide +kernel
theorem c245 : E 6 9 130 [11,2,0,0,0,0] := by decide +kernel
theorem c246 : E 6 8 138 [12,2,0,0,0,0] := by decide +kernel
theorem c247 : E 6 7 146 [13,2,0,0,0,0] := by decide +kernel
theorem c248 : E 6 6 154 [14,2,0,0,0,0] := by decide +kernel
theorem c212 : E 5 20 42 [2,0,0,0,0] := by
  refine allE_cons (c := 8) (m := 0) (rest := cms.drop 6) ?_
  intro k hk hb
  interval_cases k
  · exact c213
  · exact c235
  · exact c236
  · exact c237
  · exact c238
  · exact c239
  · exact c240
  · exact c241
  · exact c242
  · exact c243
  · exact c244
  · exact c245
  · exact c246
  · exact c247
  · exact c248
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c250 : E 6 19 63 [0,3,0,0,0,0] := by decide +kernel
theorem c251 : E 6 18 71 [1,3,0,0,0,0] := by decide +kernel
theorem c252 : E 6 17 79 [2,3,0,0,0,0] := by decide +kernel
theorem c253 : E 6 16 87 [3,3,0,0,0,0] := by decide +kernel
theorem c254 : E 6 15 95 [4,3,0,0,0,0] := by decide +kernel
theorem c255 : E 6 14 103 [5,3,0,0,0,0] := by decide +kernel
theorem c256 : E 6 13 111 [6,3,0,0,0,0] := by decide +kernel
theorem c257 : E 6 12 119 [7,3,0,0,0,0] := by decide +kernel
theorem c258 : E 6 11 127 [8,3,0,0,0,0] := by decide +kernel
theorem c259 : E 6 10 135 [9,3,0,0,0,0] := by decide +kernel
theorem c260 : E 6 9 143 [10,3,0,0,0,0] := by decide +kernel
theorem c261 : E 6 8 151 [11,3,0,0,0,0] := by decide +kernel
theorem c249 : E 5 19 63 [3,0,0,0,0] := by
  refine allE_cons (c := 8) (m := 0) (rest := cms.drop 6) ?_
  intro k hk hb
  interval_cases k
  · exact c250
  · exact c251
  · exact c252
  · exact c253
  · exact c254
  · exact c255
  · exact c256
  · exact c257
  · exact c258
  · exact c259
  · exact c260
  · exact c261
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c263 : E 6 18 84 [0,4,0,0,0,0] := by decide +kernel
theorem c264 : E 6 17 92 [1,4,0,0,0,0] := by decide +kernel
theorem c265 : E 6 16 100 [2,4,0,0,0,0] := by decide +kernel
theorem c266 : E 6 15 108 [3,4,0,0,0,0] := by decide +kernel
theorem c267 : E 6 14 116 [4,4,0,0,0,0] := by decide +kernel
theorem c268 : E 6 13 124 [5,4,0,0,0,0] := by decide +kernel
theorem c269 : E 6 12 132 [6,4,0,0,0,0] := by decide +kernel
theorem c270 : E 6 11 140 [7,4,0,0,0,0] := by decide +kernel
theorem c271 : E 6 10 148 [8,4,0,0,0,0] := by decide +kernel
theorem c262 : E 5 18 84 [4,0,0,0,0] := by
  refine allE_cons (c := 8) (m := 0) (rest := cms.drop 6) ?_
  intro k hk hb
  interval_cases k
  · exact c263
  · exact c264
  · exact c265
  · exact c266
  · exact c267
  · exact c268
  · exact c269
  · exact c270
  · exact c271
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c272 : E 5 17 105 [5,0,0,0,0] := by decide +kernel
theorem c273 : E 5 16 126 [6,0,0,0,0] := by decide +kernel
theorem c274 : E 5 15 147 [7,0,0,0,0] := by decide +kernel
theorem c4 : E 4 22 0 [0,0,0,0] := by
  refine allE_cons (c := 21) (m := 0) (rest := cms.drop 5) ?_
  intro k hk hb
  interval_cases k
  · exact c5
  · exact c131
  · exact c212
  · exact c249
  · exact c262
  · exact c272
  · exact c273
  · exact c274
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c278 : E 7 21 40 [0,0,0,1,0,0,0] := by decide +kernel
theorem c279 : E 7 20 41 [1,0,0,1,0,0,0] := by decide +kernel
theorem c280 : E 7 19 42 [2,0,0,1,0,0,0] := by decide +kernel
theorem c281 : E 7 18 43 [3,0,0,1,0,0,0] := by decide +kernel
theorem c282 : E 7 17 44 [4,0,0,1,0,0,0] := by decide +kernel
theorem c283 : E 7 16 45 [5,0,0,1,0,0,0] := by decide +kernel
theorem c284 : E 7 15 46 [6,0,0,1,0,0,0] := by decide +kernel
theorem c285 : E 7 14 47 [7,0,0,1,0,0,0] := by decide +kernel
theorem c286 : E 7 13 48 [8,0,0,1,0,0,0] := by decide +kernel
theorem c287 : E 7 12 49 [9,0,0,1,0,0,0] := by decide +kernel
theorem c288 : E 7 11 50 [10,0,0,1,0,0,0] := by decide +kernel
theorem c289 : E 7 10 51 [11,0,0,1,0,0,0] := by decide +kernel
theorem c290 : E 7 9 52 [12,0,0,1,0,0,0] := by decide +kernel
theorem c291 : E 7 8 53 [13,0,0,1,0,0,0] := by decide +kernel
theorem c292 : E 7 7 54 [14,0,0,1,0,0,0] := by decide +kernel
theorem c293 : E 7 6 55 [15,0,0,1,0,0,0] := by decide +kernel
theorem c294 : E 7 5 56 [16,0,0,1,0,0,0] := by decide +kernel
theorem c295 : E 7 4 57 [17,0,0,1,0,0,0] := by decide +kernel
theorem c296 : E 7 3 58 [18,0,0,1,0,0,0] := by decide +kernel
theorem c297 : E 7 2 59 [19,0,0,1,0,0,0] := by decide +kernel
theorem c298 : E 7 1 60 [20,0,0,1,0,0,0] := by decide +kernel
theorem c299 : E 7 0 61 [21,0,0,1,0,0,0] := by decide +kernel
theorem c277 : E 6 21 40 [0,0,1,0,0,0] := by
  refine allE_cons (c := 1) (m := 0) (rest := cms.drop 7) ?_
  intro k hk hb
  interval_cases k
  · exact c278
  · exact c279
  · exact c280
  · exact c281
  · exact c282
  · exact c283
  · exact c284
  · exact c285
  · exact c286
  · exact c287
  · exact c288
  · exact c289
  · exact c290
  · exact c291
  · exact c292
  · exact c293
  · exact c294
  · exact c295
  · exact c296
  · exact c297
  · exact c298
  · exact c299
theorem c300 : E 6 20 48 [1,0,1,0,0,0] := by decide +kernel
theorem c301 : E 6 19 56 [2,0,1,0,0,0] := by decide +kernel
theorem c302 : E 6 18 64 [3,0,1,0,0,0] := by decide +kernel
theorem c303 : E 6 17 72 [4,0,1,0,0,0] := by decide +kernel
theorem c304 : E 6 16 80 [5,0,1,0,0,0] := by decide +kernel
theorem c305 : E 6 15 88 [6,0,1,0,0,0] := by decide +kernel
theorem c306 : E 6 14 96 [7,0,1,0,0,0] := by decide +kernel
theorem c307 : E 6 13 104 [8,0,1,0,0,0] := by decide +kernel
theorem c308 : E 6 12 112 [9,0,1,0,0,0] := by decide +kernel
theorem c309 : E 6 11 120 [10,0,1,0,0,0] := by decide +kernel
theorem c310 : E 6 10 128 [11,0,1,0,0,0] := by decide +kernel
theorem c311 : E 6 9 136 [12,0,1,0,0,0] := by decide +kernel
theorem c312 : E 6 8 144 [13,0,1,0,0,0] := by decide +kernel
theorem c313 : E 6 7 152 [14,0,1,0,0,0] := by decide +kernel
theorem c276 : E 5 21 40 [0,1,0,0,0] := by
  refine allE_cons (c := 8) (m := 0) (rest := cms.drop 6) ?_
  intro k hk hb
  interval_cases k
  · exact c277
  · exact c300
  · exact c301
  · exact c302
  · exact c303
  · exact c304
  · exact c305
  · exact c306
  · exact c307
  · exact c308
  · exact c309
  · exact c310
  · exact c311
  · exact c312
  · exact c313
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c315 : E 6 20 61 [0,1,1,0,0,0] := by decide +kernel
theorem c316 : E 6 19 69 [1,1,1,0,0,0] := by decide +kernel
theorem c317 : E 6 18 77 [2,1,1,0,0,0] := by decide +kernel
theorem c318 : E 6 17 85 [3,1,1,0,0,0] := by decide +kernel
theorem c319 : E 6 16 93 [4,1,1,0,0,0] := by decide +kernel
theorem c320 : E 6 15 101 [5,1,1,0,0,0] := by decide +kernel
theorem c321 : E 6 14 109 [6,1,1,0,0,0] := by decide +kernel
theorem c322 : E 6 13 117 [7,1,1,0,0,0] := by decide +kernel
theorem c323 : E 6 12 125 [8,1,1,0,0,0] := by decide +kernel
theorem c324 : E 6 11 133 [9,1,1,0,0,0] := by decide +kernel
theorem c325 : E 6 10 141 [10,1,1,0,0,0] := by decide +kernel
theorem c326 : E 6 9 149 [11,1,1,0,0,0] := by decide +kernel
theorem c314 : E 5 20 61 [1,1,0,0,0] := by
  refine allE_cons (c := 8) (m := 0) (rest := cms.drop 6) ?_
  intro k hk hb
  interval_cases k
  · exact c315
  · exact c316
  · exact c317
  · exact c318
  · exact c319
  · exact c320
  · exact c321
  · exact c322
  · exact c323
  · exact c324
  · exact c325
  · exact c326
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c328 : E 6 19 82 [0,2,1,0,0,0] := by decide +kernel
theorem c329 : E 6 18 90 [1,2,1,0,0,0] := by decide +kernel
theorem c330 : E 6 17 98 [2,2,1,0,0,0] := by decide +kernel
theorem c331 : E 6 16 106 [3,2,1,0,0,0] := by decide +kernel
theorem c332 : E 6 15 114 [4,2,1,0,0,0] := by decide +kernel
theorem c333 : E 6 14 122 [5,2,1,0,0,0] := by decide +kernel
theorem c334 : E 6 13 130 [6,2,1,0,0,0] := by decide +kernel
theorem c335 : E 6 12 138 [7,2,1,0,0,0] := by decide +kernel
theorem c336 : E 6 11 146 [8,2,1,0,0,0] := by decide +kernel
theorem c337 : E 6 10 154 [9,2,1,0,0,0] := by decide +kernel
theorem c327 : E 5 19 82 [2,1,0,0,0] := by
  refine allE_cons (c := 8) (m := 0) (rest := cms.drop 6) ?_
  intro k hk hb
  interval_cases k
  · exact c328
  · exact c329
  · exact c330
  · exact c331
  · exact c332
  · exact c333
  · exact c334
  · exact c335
  · exact c336
  · exact c337
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c338 : E 5 18 103 [3,1,0,0,0] := by decide +kernel
theorem c339 : E 5 17 124 [4,1,0,0,0] := by decide +kernel
theorem c340 : E 5 16 145 [5,1,0,0,0] := by decide +kernel
theorem c275 : E 4 21 40 [1,0,0,0] := by
  refine allE_cons (c := 21) (m := 0) (rest := cms.drop 5) ?_
  intro k hk hb
  interval_cases k
  · exact c276
  · exact c314
  · exact c327
  · exact c338
  · exact c339
  · exact c340
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c343 : E 6 20 80 [0,0,2,0,0,0] := by decide +kernel
theorem c344 : E 6 19 88 [1,0,2,0,0,0] := by decide +kernel
theorem c345 : E 6 18 96 [2,0,2,0,0,0] := by decide +kernel
theorem c346 : E 6 17 104 [3,0,2,0,0,0] := by decide +kernel
theorem c347 : E 6 16 112 [4,0,2,0,0,0] := by decide +kernel
theorem c348 : E 6 15 120 [5,0,2,0,0,0] := by decide +kernel
theorem c349 : E 6 14 128 [6,0,2,0,0,0] := by decide +kernel
theorem c350 : E 6 13 136 [7,0,2,0,0,0] := by decide +kernel
theorem c351 : E 6 12 144 [8,0,2,0,0,0] := by decide +kernel
theorem c352 : E 6 11 152 [9,0,2,0,0,0] := by decide +kernel
theorem c342 : E 5 20 80 [0,2,0,0,0] := by
  refine allE_cons (c := 8) (m := 0) (rest := cms.drop 6) ?_
  intro k hk hb
  interval_cases k
  · exact c343
  · exact c344
  · exact c345
  · exact c346
  · exact c347
  · exact c348
  · exact c349
  · exact c350
  · exact c351
  · exact c352
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c353 : E 5 19 101 [1,2,0,0,0] := by decide +kernel
theorem c354 : E 5 18 122 [2,2,0,0,0] := by decide +kernel
theorem c355 : E 5 17 143 [3,2,0,0,0] := by decide +kernel
theorem c341 : E 4 20 80 [2,0,0,0] := by
  refine allE_cons (c := 21) (m := 0) (rest := cms.drop 5) ?_
  intro k hk hb
  interval_cases k
  · exact c342
  · exact c353
  · exact c354
  · exact c355
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c356 : E 4 19 120 [3,0,0,0] := by decide +kernel
theorem c3 : E 3 22 0 [0,0,0] := by
  refine allE_cons (c := 40) (m := 0) (rest := cms.drop 4) ?_
  intro k hk hb
  interval_cases k
  · exact c4
  · exact c275
  · exact c341
  · exact c356
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c360 : E 6 21 65 [0,0,0,1,0,0] := by decide +kernel
theorem c361 : E 6 20 73 [1,0,0,1,0,0] := by decide +kernel
theorem c362 : E 6 19 81 [2,0,0,1,0,0] := by decide +kernel
theorem c363 : E 6 18 89 [3,0,0,1,0,0] := by decide +kernel
theorem c364 : E 6 17 97 [4,0,0,1,0,0] := by decide +kernel
theorem c365 : E 6 16 105 [5,0,0,1,0,0] := by decide +kernel
theorem c366 : E 6 15 113 [6,0,0,1,0,0] := by decide +kernel
theorem c367 : E 6 14 121 [7,0,0,1,0,0] := by decide +kernel
theorem c368 : E 6 13 129 [8,0,0,1,0,0] := by decide +kernel
theorem c369 : E 6 12 137 [9,0,0,1,0,0] := by decide +kernel
theorem c370 : E 6 11 145 [10,0,0,1,0,0] := by decide +kernel
theorem c371 : E 6 10 153 [11,0,0,1,0,0] := by decide +kernel
theorem c359 : E 5 21 65 [0,0,1,0,0] := by
  refine allE_cons (c := 8) (m := 0) (rest := cms.drop 6) ?_
  intro k hk hb
  interval_cases k
  · exact c360
  · exact c361
  · exact c362
  · exact c363
  · exact c364
  · exact c365
  · exact c366
  · exact c367
  · exact c368
  · exact c369
  · exact c370
  · exact c371
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c373 : E 6 20 86 [0,1,0,1,0,0] := by decide +kernel
theorem c374 : E 6 19 94 [1,1,0,1,0,0] := by decide +kernel
theorem c375 : E 6 18 102 [2,1,0,1,0,0] := by decide +kernel
theorem c376 : E 6 17 110 [3,1,0,1,0,0] := by decide +kernel
theorem c377 : E 6 16 118 [4,1,0,1,0,0] := by decide +kernel
theorem c378 : E 6 15 126 [5,1,0,1,0,0] := by decide +kernel
theorem c379 : E 6 14 134 [6,1,0,1,0,0] := by decide +kernel
theorem c380 : E 6 13 142 [7,1,0,1,0,0] := by decide +kernel
theorem c381 : E 6 12 150 [8,1,0,1,0,0] := by decide +kernel
theorem c372 : E 5 20 86 [1,0,1,0,0] := by
  refine allE_cons (c := 8) (m := 0) (rest := cms.drop 6) ?_
  intro k hk hb
  interval_cases k
  · exact c373
  · exact c374
  · exact c375
  · exact c376
  · exact c377
  · exact c378
  · exact c379
  · exact c380
  · exact c381
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c382 : E 5 19 107 [2,0,1,0,0] := by decide +kernel
theorem c383 : E 5 18 128 [3,0,1,0,0] := by decide +kernel
theorem c384 : E 5 17 149 [4,0,1,0,0] := by decide +kernel
theorem c358 : E 4 21 65 [0,1,0,0] := by
  refine allE_cons (c := 21) (m := 0) (rest := cms.drop 5) ?_
  intro k hk hb
  interval_cases k
  · exact c359
  · exact c372
  · exact c382
  · exact c383
  · exact c384
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c385 : E 4 20 105 [1,1,0,0] := by decide +kernel
theorem c386 : E 4 19 145 [2,1,0,0] := by decide +kernel
theorem c357 : E 3 21 65 [1,0,0] := by
  refine allE_cons (c := 40) (m := 0) (rest := cms.drop 4) ?_
  intro k hk hb
  interval_cases k
  · exact c358
  · exact c385
  · exact c386
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c387 : E 3 20 130 [2,0,0] := by decide +kernel
theorem c2 : E 2 22 0 [0,0] := by
  refine allE_cons (c := 65) (m := 0) (rest := cms.drop 3) ?_
  intro k hk hb
  interval_cases k
  · exact c3
  · exact c357
  · exact c387
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c391 : E 5 21 96 [0,0,0,1,0] := by decide +kernel
theorem c392 : E 5 20 117 [1,0,0,1,0] := by decide +kernel
theorem c393 : E 5 19 138 [2,0,0,1,0] := by decide +kernel
theorem c390 : E 4 21 96 [0,0,1,0] := by
  refine allE_cons (c := 21) (m := 0) (rest := cms.drop 5) ?_
  intro k hk hb
  interval_cases k
  · exact c391
  · exact c392
  · exact c393
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c394 : E 4 20 136 [1,0,1,0] := by decide +kernel
theorem c389 : E 3 21 96 [0,1,0] := by
  refine allE_cons (c := 40) (m := 0) (rest := cms.drop 4) ?_
  intro k hk hb
  interval_cases k
  · exact c390
  · exact c394
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c388 : E 2 21 96 [1,0] := by
  refine allE_cons (c := 65) (m := 0) (rest := cms.drop 3) ?_
  intro k hk hb
  interval_cases k
  · exact c389
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c1 : E 1 22 0 [0] := by
  refine allE_cons (c := 96) (m := 0) (rest := cms.drop 2) ?_
  intro k hk hb
  interval_cases k
  · exact c2
  · exact c388
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
theorem c395 : E 1 21 133 [1] := by decide +kernel
theorem c : E 0 22 0 [] := by
  refine allE_cons (c := 133) (m := 0) (rest := cms.drop 1) ?_
  intro k hk hb
  interval_cases k
  · exact c1
  · exact c395
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)

theorem split_ok : splitCheck vals psN ks cms bud tabA tabB = true := c

end LeapsInBounds.Proofs.BookRamsey3822
