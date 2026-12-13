import DangerCases
import ReplaceMix
import LeftSpan

namespace E949.Ranked
open scoped Classical
noncomputable section
variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    {ht : ι → α} {rk : ι → ι → α} {side : ι → Option Bool}
    {A B U : Set (ι → ℚ)} {x y q d : ι → ℚ} {ξ η k : ι} {c : ℚ}

namespace InitialGeometry
variable (g : InitialGeometry ht rk side A B x y ξ η)
    (h : OrientedPair ht rk (initialSpectrum A B x y side) U q d k c)
include g h


theorem projected [Fintype U] {γ : U → ℚ}
    (formula : ∀ i, d i = 2*c*q i + ∑ u, γ u * (q+u.val) i)
    (mix : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u)) :
    (∃ a : ℚ, ∀ i, side i = some false → q i = a*x i) ∧
    (∀ u ∈ U, ∃ b : ℚ, ∀ i, side i = some false → u i = b*x i) ∧
    (∀ i, side i = some false → x i ≠ 0 → i ∈ active U) := by
  obtain ⟨o,ne⟩ := g.eta_propagates h mix
  obtain ⟨a,ha,span⟩ := left_span (L := {i | side i = some false}) h.pos formula
    (g.left_multiple h.diff ((h.diff_ne η o).mpr ne))
    (fun u hu => g.left_multiple (h.points u hu) ((h.point_ne η o hu).mpr ne))
  exact ⟨⟨a,ha⟩,span,left_active (L := {i | side i = some false}) span g.left (g.location h mix).1⟩

theorem pure_centre [Fintype U] {γ : U → ℚ}
    (formula : ∀ i, d i = 2*c*q i + ∑ u, γ u * (q+u.val) i)
    (mix : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u)) (pure : ¬ Mixed side q) :
    q ξ = 0 ∧ d ∈ B ∧
      ((∀ u ∈ U, ∃ z ∈ dyHull (insert x (offsets side B y)), q+u = y+z) ∨
       (∀ u ∈ U, ∃ z ∈ dyHull (insert x (offsets side B y)), q+u = -(y+z))) := by
  have zero : q ξ = 0 := by
    by_contra hn
    exact pure ⟨⟨ξ,g.left,hn⟩,⟨η,g.right,(g.eta_propagates h mix).2⟩⟩
  refine ⟨zero,?_⟩
  rcases g.dichotomy h mix with ha|⟨md,hb⟩
  · exact ha
  exfalso
  apply (g.marked h.diff md).1
  have all : ∀ u : U, (q+u.val) ξ = 0 := fun u => g.rb _ (hb _ u.property) _ g.left
  rw [formula]
  simp [all,zero]

theorem offset_exists [Fintype U] {γ : U → ℚ} (total : (∑ u, γ u) = -c)
    (formula : ∀ i, d i = 2*c*q i + ∑ u, γ u * (q+u.val) i)
    (mix : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u)) (pure : ¬ Mixed side q) :
    (offsets side B y).Nonempty := by
  obtain ⟨zero,db,points⟩ := g.pure_centre h formula mix pure
  by_contra none
  have unique : ∀ z ∈ dyHull (insert x (offsets side B y)), z = x := by
    intro z hz
    obtain ⟨a,ha⟩ := dyHull_mix.mp hz
    clear hz
    induction ha with
    | point => rfl
    | offset hu => exact (none ⟨_,hu⟩).elim
    | pair _ _ ih ik =>
      rw [ih,ik]
      funext i
      simp only [mid]
      ring
  have impossible : ∀ t : ℚ, t ≠ 0 → (∀ u : U, (q+u.val) ξ = t) → False := by
    intro t nt he
    have eq := formula ξ
    simp only [zero,mul_zero,zero_add,he,← Finset.sum_mul,total,g.rb d db ξ g.left] at eq
    exact mul_ne_zero (neg_ne_zero.mpr h.pos.ne') nt eq.symm
  rcases points with hp|hp
  · apply impossible (x ξ) g.useLeft
    intro u
    obtain ⟨z,hz,e⟩ := hp _ u.property
    rw [e,unique _ hz,Pi.add_apply,g.ry _ g.left,zero_add]
  · apply impossible (-x ξ) (neg_ne_zero.mpr g.useLeft)
    intro u
    obtain ⟨z,hz,e⟩ := hp _ u.property
    rw [e,unique _ hz,Pi.neg_apply,Pi.add_apply,g.ry _ g.left,zero_add]

theorem replacement [Fintype U] {γ : U → ℚ} (total : (∑ u, γ u) = -c)
    (formula : ∀ i, d i = 2*c*q i + ∑ u, γ u * (q+u.val) i)
    (mix : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u)) (pure : ¬ Mixed side q) :
    ∃ w ∈ offsets side B y, q ξ = 0 ∧ d ∈ B ∧
      (∀ u ∈ U, q+replaceMap ξ x w u ∈ B) ∧
      active (replaceMap ξ x w '' U) ⊆ rootCoords side ∧
      rank ht rk (active (replaceMap ξ x w '' U)) < rank ht rk (active U) := by
  obtain ⟨w,hw⟩ := g.offset_exists h total formula mix pure
  obtain ⟨zero,db,points⟩ := g.pure_centre h formula mix pure
  have mapped : ∀ z ∈ dyHull (insert x (offsets side B y)),
      replaceMap ξ x w (y+z) ∈ B := by
    intro z hz
    have off := replace_offset (a₀ := 0) (u := z) g.useLeft rfl hw
      (fun _ hu => hu.1 ξ (by simp [g.left])) g.closed (by rwa [zero_add])
    rw [zero_add] at off
    rw [map_add,replace_fixed x w (g.ry _ g.left)]
    exact off.2
  have tests : ∀ u ∈ U, q+replaceMap ξ x w u ∈ B := by
    intro u hu
    rw [← show replaceMap ξ x w q = q from replace_fixed x w zero,← map_add]
    rcases points with hp|hp
    · obtain ⟨z,hz,e⟩ := hp u hu
      rw [e]
      exact mapped _ hz
    · obtain ⟨z,hz,e⟩ := hp u hu
      rw [e,map_neg]
      exact g.symB _ (mapped _ hz)
  have sub : active (replaceMap ξ x w '' U) ⊆ rootCoords side := by
    intro i hi
    obtain ⟨_,⟨u,hu,rfl⟩,ne⟩ := mem_active.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    cases e : side i with
    | none => rfl
    | some b =>
      exfalso
      apply ne
      cases b with
      | false =>
        have left : q i = 0 := by
          by_contra hn
          exact pure ⟨⟨i,e,hn⟩,⟨η,g.right,(g.eta_propagates h mix).2⟩⟩
        have hv := g.rb _ (tests u hu) _ e
        rwa [Pi.add_apply,left,zero_add] at hv
      | true =>
        have uz : u i = 0 := by
          by_contra hn
          exact (g.location h mix).2.2.1 i e (mem_active.mpr ⟨u,hu,hn⟩)
        change u i - u ξ / x ξ * (x i - w i) = 0
        rw [uz,g.lx _ e,hw.1 i (by simp [e]),sub_zero,mul_zero,sub_zero]
  exact ⟨w,hw,zero,db,tests,sub,lt_of_le_of_lt (rank_mono ht rk sub)
    (g.lowRoot.trans_le (g.location h mix).2.2.2.1)⟩

#print axioms projected
#print axioms replacement
end InitialGeometry
end
end E949.Ranked

