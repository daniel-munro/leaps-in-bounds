module

public import LeapsInBounds.Proofs.U11.Sides
public import LeapsInBounds.Proofs.U11.Rhombus

/-!
# Excluding the matched pair

The two tips have even total degree. After accounting for their contacts with
the two centers and their private neighbors, an even number of contacts are
left for the three remote points. Each can see at most one tip, so one sees
neither, forcing three parallelograms if there is an edge between the sides.
-/

namespace LeapsInBounds.Proofs.U11
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10
open Classical

variable {s : Finset Plane} {a b x : Plane}

namespace Joined
variable (h : Joined s a b)
include h

private theorem to_tips :
    links (near a s) (tips s a b) =
      2 + (2 * unitPairs (tips s a b) + links (side s a b) (tips s a b)) := by
  have full : near b (tips s a b) = tips s a b := by
    ext x; simp only [mem_near,mem_tips]; grind
  unfold links
  rw [h.partition,sum_insert (center_out _ _ _), sum_union (disjointTS _ _ _),
      degree_sum,full,h.two]

private theorem balance :
    links (remote s a b) (tips s a b) + 2 * unitPairs (tips s a b) =
      2 * links (side s a b) (side s b a) := by
  have sub := union_subset (near_subset a s) (near_subset b s)
  have overlap : near a s ∩ near b s = tips s a b := by
    ext x; simp only [mem_inter,mem_near,mem_tips]; grind
  have add : links (remote s a b) (tips s a b) + links (near a s ∪ near b s) (tips s a b)
      = links s (tips s a b) := by
    unfold links remote
    exact sum_sdiff sub
  have inc : links (near a s ∪ near b s) (tips s a b) + 2 * unitPairs (tips s a b) =
      links (near a s) (tips s a b) + links (near b s) (tips s a b) := by
    unfold links
    rw [← sum_union_inter,overlap,degree_sum]
  have ba := h.swap.to_tips
  rw [tips_comm s b a] at ba
  have right := h.swap.side_degrees
  rw [tips_comm s b a,flip (side s b a) (side s a b)] at right
  rw [flip s,h.tip_degrees] at add
  have := h.to_tips
  have := h.side_degrees
  omega

private theorem at_most_one (hx : x ∈ remote s a b) : (near x (tips s a b)).card ≤ 1 := by
  have xb : x ≠ b := fun e => (mem_remote.mp hx).2.1 (e.symm ▸ h.edge)
  have xa : x ≠ a := fun e => (mem_remote.mp hx).2.2 (e.symm ▸ h.swap.edge)
  by_contra! htwo
  have eq := eq_of_subset_of_card_le (near_subset x (tips s a b)) (by rw [h.two]; omega)
  obtain ⟨p,q,hpq,ep⟩ := card_eq_two.mp h.two
  have pb : p ∈ tips s a b := by rw [ep]; simp
  have qb : q ∈ tips s a b := by rw [ep]; simp
  have xp := (mem_near.mp (eq.symm ▸ pb : p ∈ near x (tips s a b))).2
  have xq := (mem_near.mp (eq.symm ▸ qb : q ∈ near x (tips s a b))).2
  have ab : a ≠ b := by have := h.edge; grind [dist_self]
  have left (y : Plane) (hy : y ∈ ({x,a,b} : Finset Plane)) : dist y p = 1 := by
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact xp
    · exact (mem_tips.mp pb).1.2
    · exact (mem_tips.mp pb).2
  have right : near q {x,a,b} = {x,a,b} := by
    apply Subset.antisymm (near_subset _ _)
    intro y hy
    apply mem_near.mpr
    refine ⟨hy, (dist_comm _ _).trans ?_⟩
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact xq
    · exact (mem_tips.mp qb).1.2
    · exact (mem_tips.mp qb).2
  have cap := common_bound hpq.symm left
  rw [right] at cap
  simp [xa,xb,ab] at cap

private theorem side_full (hx : x ∈ remote s a b) (hz : (near x (tips s a b)).card = 0) :
    near x (near a s) = side s a b := by
  obtain ⟨xs,ax,bx⟩ := mem_remote.mp hx
  have xa : x ≠ a := by intro e; subst x; exact bx h.swap.edge
  have cap := h.double xs xa ax
  apply eq_of_subset_of_card_le _ (by rw [h.side_two,cap])
  intro y hy
  obtain ⟨hy,xy⟩ := mem_near.mp hy
  obtain ⟨ys,ay⟩ := mem_near.mp hy
  have yb : y ≠ b := by intro e; subst y; exact bx ((dist_comm _ _).trans xy)
  refine mem_side.mpr ⟨⟨yb,ys,ay⟩,fun by' => ?_⟩
  have pos := card_pos.mpr (show (near x (tips s a b)).Nonempty from
    ⟨y,mem_near.mpr ⟨mem_tips.mpr ⟨⟨ys,ay⟩,by'⟩,xy⟩⟩)
  omega

private theorem some_blank : ∃ x ∈ remote s a b, (near x (tips s a b)).card = 0 := by
  by_contra! hne
  have full := exact_links (s := remote s a b) (t := tips s a b) (k := 1)
    (fun x hx => by have := h.at_most_one hx; have := hne x hx; omega)
  rw [h.remote_size] at full
  have := h.balance
  omega

private theorem no_crossing : links (side s a b) (side s b a) = 0 := by
  obtain ⟨x,hx,hz⟩ := h.some_blank
  have full := h.side_full hx hz
  have other := h.swap.side_full (by rwa [remote_comm] : x ∈ remote s b a)
    (by rwa [tips_comm] : (near x (tips s b a)).card = 0)
  have xa : x ≠ a := by intro e; subst x; exact (mem_remote.mp hx).2.2 h.swap.edge
  have xb : x ≠ b := by intro e; subst x; exact (mem_remote.mp hx).2.1 h.edge
  unfold links
  refine sum_eq_zero fun u hu => ?_
  by_contra! hn
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hw,uw⟩ := mem_near.mp hw
  have first := card_erase_of_mem hu
  have second := card_erase_of_mem hw
  rw [h.side_two] at first
  rw [h.swap.side_two] at second
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < ((side s a b).erase u).card)
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((side s b a).erase w).card)
  obtain ⟨vu,hv⟩ := mem_erase.mp hv
  obtain ⟨zw,hz⟩ := mem_erase.mp hz
  have vz : v ≠ z := by intro e; subst z; exact disjoint_left.mp (disjointSS s a b) hv hz
  have xleft (y : Plane) (hy : y ∈ side s a b) : dist x y = 1 :=
    (mem_near.mp (by rwa [full] : y ∈ near x (near a s))).2
  have xright (y : Plane) (hy : y ∈ side s b a) : dist x y = 1 :=
    (mem_near.mp (by rwa [other] : y ∈ near x (near b s))).2
  exact no_rectangle h.edge xa xb vu.symm zw.symm vz
    (mem_side.mp hw).1.1.symm (mem_side.mp hu).1.1.symm
    (mem_side.mp hu).1.2.2 (mem_side.mp hv).1.2.2
    (mem_side.mp hw).1.2.2 (mem_side.mp hz).1.2.2
    (xleft u hu) (xleft v hv) (xright w hw) (xright z hz) uw

public theorem impossible : False := by
  have balance := h.balance
  rw [h.no_crossing] at balance
  have zero : links (remote s a b) (tips s a b) = 0 := by omega
  unfold links at zero
  have every (x : Plane) (hx : x ∈ remote s a b) (y : Plane) (hy : y ∈ side s a b) :
      dist x y = 1 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero x hx
    exact (mem_near.mp (by rwa [h.side_full hx hz] : y ∈ near x (near a s))).2
  obtain ⟨u,v,hu,hv,uv⟩ := one_lt_card_iff.mp (by rw [h.side_two]; decide : 1 < (side s a b).card)
  have cap := common_bound uv.symm (fun x hx => every x hx u hu)
  have sub : remote s a b ⊆ near v (remote s a b) :=
    fun x hx => mem_near.mpr ⟨hx,(dist_comm _ _).trans (every x hx v hv)⟩
  have := (card_le_card sub).trans cap
  rw [h.remote_size] at this
  omega

end Joined
end LeapsInBounds.Proofs.U11
