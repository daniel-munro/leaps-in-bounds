module
public import LeapsInBounds.Proofs.TripleSix.Explore000
public import LeapsInBounds.Proofs.TripleSix.Explore001
public import LeapsInBounds.Proofs.TripleSix.Explore002
public import LeapsInBounds.Proofs.TripleSix.Explore003
public import LeapsInBounds.Proofs.TripleSix.Explore004
public import LeapsInBounds.Proofs.TripleSix.Explore005
public import LeapsInBounds.Proofs.TripleSix.Explore006
public import LeapsInBounds.Proofs.TripleSix.Explore007
public import LeapsInBounds.Proofs.TripleSix.Explore008
public import LeapsInBounds.Proofs.TripleSix.Explore009
public import LeapsInBounds.Proofs.TripleSix.Explore010
public import LeapsInBounds.Proofs.TripleSix.Explore011
public import LeapsInBounds.Proofs.TripleSix.Explore012
public import LeapsInBounds.Proofs.TripleSix.Explore013
public import LeapsInBounds.Proofs.TripleSix.Explore014
public import LeapsInBounds.Proofs.TripleSix.Explore015
public import LeapsInBounds.Proofs.TripleSix.Explore016
public import LeapsInBounds.Proofs.TripleSix.Explore017
public import LeapsInBounds.Proofs.TripleSix.Explore018
public import LeapsInBounds.Proofs.TripleSix.Explore019
public import LeapsInBounds.Proofs.TripleSix.Explore020
public import LeapsInBounds.Proofs.TripleSix.Explore021
public import LeapsInBounds.Proofs.TripleSix.Explore022
public import LeapsInBounds.Proofs.TripleSix.Explore023
public import LeapsInBounds.Proofs.TripleSix.Explore024
public import LeapsInBounds.Proofs.TripleSix.Explore025
public import LeapsInBounds.Proofs.TripleSix.Explore026
public import LeapsInBounds.Proofs.TripleSix.Explore027
public import LeapsInBounds.Proofs.TripleSix.Explore028
public import LeapsInBounds.Proofs.TripleSix.Explore029
public import LeapsInBounds.Proofs.TripleSix.Explore030
public import LeapsInBounds.Proofs.TripleSix.Explore031
public import LeapsInBounds.Proofs.TripleSix.Explore032
public import LeapsInBounds.Proofs.TripleSix.Explore033
public import LeapsInBounds.Proofs.TripleSix.Explore034
public import LeapsInBounds.Proofs.TripleSix.Explore035
public import LeapsInBounds.Proofs.TripleSix.Explore036
public import LeapsInBounds.Proofs.TripleSix.Explore037
public import LeapsInBounds.Proofs.TripleSix.Explore038
public import LeapsInBounds.Proofs.TripleSix.Explore039
public import LeapsInBounds.Proofs.TripleSix.Explore040
public import LeapsInBounds.Proofs.TripleSix.Explore041
public import LeapsInBounds.Proofs.TripleSix.Explore042
public import LeapsInBounds.Proofs.TripleSix.Explore043

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix.Catalogue
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem done4 : Covers accepts 9 path4 :=
  branches [50, 60, 81, 82, 92, 114, 193, 209, 210, 449] (by decide +kernel) ⟨done5, done6, done7, done8, done9, done10, done11, done12, done13, done14, True.intro⟩

theorem done2 : Covers accepts 10 path2 :=
  branches [28, 49] (by decide +kernel) ⟨done3, done4, True.intro⟩

theorem done17 : Covers accepts 9 path17 :=
  branches [44, 60, 73, 74, 90, 108, 193, 201, 202, 449] (by decide +kernel) ⟨done18, done19, done20, done21, done22, done23, done24, done25, done26, done27, True.intro⟩

theorem done28 : Covers accepts 9 path28 :=
  branches [50, 54, 67, 74, 78, 114, 193, 195, 202, 449] (by decide +kernel) ⟨done29, done30, done31, done32, done33, done34, done35, done36, done37, done38, True.intro⟩

theorem done46 : Covers accepts 8 path46 :=
  branches [30, 45, 51, 76, 77, 78, 82, 83, 86, 90, 92, 97, 99, 101, 105, 108, 113, 114, 204, 210, 225] (by decide +kernel) ⟨done47, done48, done49, done50, done51, done52, done53, done54, done55, done56, done57, done58, done59, done60, done61, done62, done63, done64, done65, done66, done67, True.intro⟩

theorem done75 : Covers accepts 8 path75 :=
  branches [30, 45, 53, 54, 60, 75, 82, 83, 86, 90, 97, 99, 101, 105, 113, 114, 116, 137, 138, 139, 140, 141, 142, 150, 154, 156, 165, 169, 172, 180, 195, 201, 202, 210, 225, 393, 394, 396] (by decide +kernel) ⟨done76, done77, done78, done79, done80, done81, done82, done83, done84, done85, done86, done87, done88, done89, done90, done91, done92, done93, done94, done95, done96, done97, done98, done99, done100, done101, done102, done103, done104, done105, done106, done107, done108, done109, done110, done111, done112, done113, True.intro⟩

theorem done116 : Covers accepts 8 path116 :=
  branches [30, 51, 53, 54, 60, 75, 77, 78, 92, 97, 99, 101, 105, 108, 113, 116, 131, 138, 139, 142, 146, 147, 150, 154, 156, 163, 177, 178, 180, 195, 201, 202, 204, 225, 387, 394, 402] (by decide +kernel) ⟨done117, done118, done119, done120, done121, done122, done123, done124, done125, done126, done127, done128, done129, done130, done131, done132, done133, done134, done135, done136, done137, done138, done139, done140, done141, done142, done143, done144, done145, done146, done147, done148, done149, done150, done151, done152, done153, True.intro⟩

theorem done155 : Covers accepts 8 path155 :=
  branches [90, 92, 105, 108, 113, 114, 116, 154, 156, 172, 177, 178, 180, 201, 202, 204, 210, 225, 394, 396, 402] (by decide +kernel) ⟨done156, done157, done158, done159, done160, done161, done162, done163, done164, done165, done166, done167, done168, done169, done170, done171, done172, done173, done174, done175, done176, True.intro⟩

theorem done178 : Covers accepts 8 path178 :=
  branches [99, 101, 108, 114, 116, 142, 150, 165, 172, 178, 180, 195, 202, 204, 210, 225, 394, 396, 402] (by decide +kernel) ⟨done179, done180, done181, done182, done183, done184, done185, done186, done187, done188, done189, done190, done191, done192, done193, done194, done195, done196, done197, True.intro⟩

theorem done198 : Covers accepts 8 path198 :=
  branches [45, 51, 53, 54, 60, 75, 77, 78, 83, 86, 90, 92, 108, 114, 116, 131, 137, 139, 141, 147, 161, 163, 165, 169, 172, 177, 178, 180, 195, 201, 202, 204, 210, 387, 393, 417] (by decide +kernel) ⟨done199, done200, done201, done202, done203, done204, done205, done206, done207, done208, done209, done210, done211, done212, done213, done214, done215, done216, done217, done218, done219, done220, done221, done222, done223, done224, done225, done226, done227, done228, done229, done230, done231, done232, done233, done234, True.intro⟩

theorem done236 : Covers accepts 8 path236 :=
  branches [105, 108, 113, 114, 116, 156, 169, 172, 177, 178, 180, 201, 202, 204, 210, 225, 393, 396, 417] (by decide +kernel) ⟨done237, done238, done239, done240, done241, done242, done243, done244, done245, done246, done247, done248, done249, done250, done251, done252, done253, done254, done255, True.intro⟩

theorem done257 : Covers accepts 8 path257 :=
  branches [113, 116, 141, 150, 156, 165, 177, 180, 195, 201, 204, 210, 225, 393, 396, 417] (by decide +kernel) ⟨done258, done259, done260, done261, done262, done263, done264, done265, done266, done267, done268, done269, done270, done271, done272, done273, True.intro⟩

theorem done274 : Covers accepts 8 path274 :=
  branches [114, 116, 150, 163, 165, 172, 178, 180, 195, 202, 204, 210, 225, 387, 402, 417] (by decide +kernel) ⟨done275, done276, done277, done278, done279, done280, done281, done282, done283, done284, done285, done286, done287, done288, done289, done290, True.intro⟩

theorem done291 : Covers accepts 8 path291 :=
  branches [116, 147, 150, 156, 165, 177, 180, 195, 201, 204, 210, 225, 387, 402, 417] (by decide +kernel) ⟨done292, done293, done294, done295, done296, done297, done298, done299, done300, done301, done302, done303, done304, done305, done306, True.intro⟩

theorem done308 : Covers accepts 7 path308 :=
  branches [116, 141, 142, 147, 150, 154, 156, 163, 165, 169, 172, 177, 178, 180, 195, 201, 202, 204, 210, 225, 396, 402, 417] (by decide +kernel) ⟨done309, done310, done311, done312, done313, done314, done315, done316, done317, done318, done319, done320, done321, done322, done323, done324, done325, done326, done327, done328, done329, done330, done331, True.intro⟩

theorem done344 : Covers accepts 7 path344 :=
  branches [180, 195, 201, 202, 204, 210, 225, 269, 270, 275, 278, 282, 284, 291, 293, 297, 300, 305, 306, 308, 332, 338, 353, 396, 402, 417] (by decide +kernel) ⟨done345, done346, done347, done348, done349, done350, done351, done352, done353, done354, done355, done356, done357, done358, done359, done360, done361, done362, done363, done364, done365, done366, done367, done368, done369, done370, True.intro⟩

theorem done307 : Covers accepts 8 path307 :=
  branches [116, 141, 142, 147, 150, 154, 156, 163, 165, 169, 172, 177, 178, 180, 195, 201, 202, 204, 210, 225, 396, 402, 417] (by decide +kernel) ⟨done308, done332, done333, done334, done335, done336, done337, done338, done339, done340, done341, done342, done343, done344, done371, done372, done373, done374, done375, done376, done377, done378, done379, True.intro⟩

theorem done383 : Covers accepts 8 path383 :=
  branches [204, 210, 225, 267, 269, 270, 278, 282, 284, 293, 297, 300, 308, 323, 329, 330, 332, 338, 353] (by decide +kernel) ⟨done384, done385, done386, done387, done388, done389, done390, done391, done392, done393, done394, done395, done396, done397, done398, done399, done400, done401, done402, True.intro⟩

theorem done403 : Covers accepts 8 path403 :=
  branches [210, 225, 267, 270, 275, 278, 282, 284, 291, 305, 306, 308, 323, 329, 330, 332, 338, 353] (by decide +kernel) ⟨done404, done405, done406, done407, done408, done409, done410, done411, done412, done413, done414, done415, done416, done417, done418, done419, done420, done421, True.intro⟩

theorem done422 : Covers accepts 8 path422 :=
  branches [225, 267, 269, 275, 291, 293, 297, 300, 305, 306, 308, 323, 329, 330, 332, 338, 353] (by decide +kernel) ⟨done423, done424, done425, done426, done427, done428, done429, done430, done431, done432, done433, done434, done435, done436, done437, done438, done439, True.intro⟩

theorem done39 : Covers accepts 9 path39 :=
  branches [30, 44, 45, 49, 50, 51, 52, 53, 54, 60, 67, 73, 74, 75, 76, 77, 78, 82, 83, 86, 90, 92, 97, 99, 101, 105, 108, 113, 114, 116, 195, 201, 202, 204, 210, 225] (by decide +kernel) ⟨done40, done41, done42, done43, done44, done45, done46, done68, done69, done70, done71, done72, done73, done74, done75, done114, done115, done116, done154, done155, done177, done178, done198, done235, done236, done256, done257, done274, done291, done307, done380, done381, done382, done383, done403, done422, True.intro⟩

theorem done442 : Covers accepts 8 path442 :=
  branches [58, 90, 106, 114, 169, 170, 177, 178, 201, 202, 210, 393, 417] (by decide +kernel) ⟨done443, done444, done445, done446, done447, done448, done449, done450, done451, done452, done453, done454, done455, True.intro⟩

theorem done456 : Covers accepts 8 path456 :=
  branches [78, 106, 108, 163, 165, 170, 172, 195, 202, 204, 387, 417] (by decide +kernel) ⟨done457, done458, done459, done460, done461, done462, done463, done464, done465, done466, done467, done468, True.intro⟩

theorem done469 : Covers accepts 8 path469 :=
  branches [139, 141, 147, 170, 172, 178, 180, 387, 393] (by decide +kernel) ⟨done470, done471, done472, done473, done474, done475, done476, done477, done478, True.intro⟩

theorem done486 : Covers accepts 7 path486 :=
  branches [170, 172, 177, 178, 180, 195, 197, 201, 202, 204, 209, 210, 212, 267, 269, 275, 291, 293, 297, 298, 300, 305, 306, 308, 323, 329, 330, 332, 338, 387, 389, 393, 401, 417, 449] (by decide +kernel) ⟨done487, done488, done489, done490, done491, done492, done493, done494, done495, done496, done497, done498, done499, done500, done501, done502, done503, done504, done505, done506, done507, done508, done509, done510, done511, done512, done513, done514, done515, done516, done517, done518, done519, done520, done521, True.intro⟩

theorem done522 : Covers accepts 7 path522 :=
  branches [172, 177, 178, 180, 195, 197, 201, 202, 204, 209, 210, 212, 267, 269, 291, 293, 297, 298, 300, 305, 306, 308, 329, 330, 332, 387, 389, 393, 401, 417, 449] (by decide +kernel) ⟨done523, done524, done525, done526, done527, done528, done529, done530, done531, done532, done533, done534, done535, done536, done537, done538, done539, done540, done541, done542, done543, done544, done545, done546, done547, done548, done549, done550, done551, done552, done553, True.intro⟩

theorem done556 : Covers accepts 7 path556 :=
  branches [180, 195, 197, 201, 202, 204, 209, 210, 212, 269, 275, 291, 293, 297, 298, 300, 305, 306, 308, 332, 338, 387, 389, 393, 401, 417, 449] (by decide +kernel) ⟨done557, done558, done559, done560, done561, done562, done563, done564, done565, done566, done567, done568, done569, done570, done571, done572, done573, done574, done575, done576, done577, done578, done579, done580, done581, done582, done583, True.intro⟩

theorem done485 : Covers accepts 8 path485 :=
  branches [170, 172, 177, 178, 180, 195, 197, 201, 202, 204, 209, 210, 212, 267, 269, 275, 291, 293, 297, 298, 300, 305, 306, 308, 323, 329, 330, 332, 338, 387, 389, 393, 401, 417, 449] (by decide +kernel) ⟨done486, done522, done554, done555, done556, done584, done585, done586, done587, done588, done589, done590, done591, done592, done593, done594, done595, done596, done597, done598, done599, done600, done601, done602, done603, done604, done605, done606, done607, done608, done609, done610, done611, done612, done613, True.intro⟩

theorem done620 : Covers accepts 6 path620 :=
  branches [170, 172, 177, 178, 180, 195, 197, 201, 202, 204, 209, 210, 212, 267, 269, 275, 291, 293, 297, 298, 300, 305, 306, 308, 323, 329, 330, 332, 338] (by decide +kernel) ⟨done621, done622, done623, done624, done625, done626, done627, done628, done629, done630, done631, done632, done633, done634, done635, done636, done637, done638, done639, done640, done641, done642, done643, done644, done645, done646, done647, done648, done649, True.intro⟩

theorem done619 : Covers accepts 7 path619 :=
  branches [170, 172, 177, 178, 180, 195, 197, 201, 202, 204, 209, 210, 212, 267, 269, 275, 291, 293, 297, 298, 300, 305, 306, 308, 323, 329, 330, 332, 338] (by decide +kernel) ⟨done620, done650, done651, done652, done653, done654, done655, done656, done657, done658, done659, done660, done661, done662, done663, done664, done665, done666, done667, done668, done669, done670, done671, done672, done673, done674, done675, done676, done677, True.intro⟩

theorem done614 : Covers accepts 8 path614 :=
  branches [43, 139, 163, 169, 170] (by decide +kernel) ⟨done615, done616, done617, done618, done619, True.intro⟩

theorem done440 : Covers accepts 9 path440 :=
  branches [43, 46, 58, 106, 131, 137, 139, 161, 163, 169, 170, 385, 387, 393, 417] (by decide +kernel) ⟨done441, done442, done456, done469, done479, done480, done481, done482, done483, done484, done485, done614, done678, done679, done680, True.intro⟩

theorem done15 : Covers accepts 10 path15 :=
  branches [26, 35, 41, 42, 97] (by decide +kernel) ⟨done16, done17, done28, done39, done440, True.intro⟩

theorem done1 : Covers accepts 11 path1 :=
  branches [11, 25] (by decide +kernel) ⟨done2, done15, True.intro⟩

theorem done0 : Covers accepts 12 path0 :=
  branches [7] (by decide +kernel) ⟨done1, True.intro⟩


theorem all (X : List ℕ) (h : Link X) :
    ∃ i < 107, ∃ p q, Permutes (encode X) (diagram i) p q :=
  accepted (check_links done0 X h)

end LeapsInBounds.Proofs.TripleSix.Catalogue
