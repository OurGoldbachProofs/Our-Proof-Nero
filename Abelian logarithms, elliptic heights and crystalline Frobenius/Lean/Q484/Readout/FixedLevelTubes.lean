import Q484.Readout.TubeExistence
import Q484.Readout.GridChartChoice

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase

private theorem finiteTubeBounds {α : Type} [Finite α] (R W : α → ℝ)
    (h : ∀ a, 0 < R a) :
    ∃ r B : ℝ, 0 < r ∧ r ≤ 1 ∧ 2 ≤ B ∧ ∀ a, r < R a ∧ W a ≤ B := by
  classical
  letI := Fintype.ofFinite α
  suffices ∀ s : Finset α, ∃ r B : ℝ, 0 < r ∧ r ≤ 1 ∧ 2 ≤ B ∧
      ∀ a ∈ s, r < R a ∧ W a ≤ B by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,2,one_pos,le_rfl,le_rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,B,hr,h1,hB,hs⟩ := ih
    refine ⟨min r (R a / 2), max B (W a), lt_min hr (half_pos (h a)),
      (min_le_left _ _).trans h1, hB.trans (le_max_left _ _), ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨(min_le_right _ _).trans_lt (half_lt_self (h _)),le_max_right _ _⟩
    · exact ⟨(min_le_left _ _).trans_lt (hs b hb).1,(hs b hb).2.trans (le_max_left _ _)⟩

set_option maxHeartbeats 2800000 in
theorem fixedLevelTubes {K L : Type} [Field K] [Field L] [Algebra K L] [Finite (L →+* ℂ)]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (keep : FullGrid (Fin n) N → Prop)
    (hm : ∀ x, keep x → ∀ j, (gridBlock Q label x j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (he : ∀ ψ : L →+* ℂ, letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra
      ∃ exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ,
        complexExponential E exp) :
    ∃ r W : ℝ, 0 < r ∧ r ≤ 1 ∧ 2 ≤ W ∧
      ∀ x, keep x → ∀ ψ j u (w : Fin n → ℂ), ‖w‖ ≤ r →
      ∃ z, sectionTube C c good ψ (gridBlock Q label x j) (C.coord u) w z ∧ ‖z‖ ≤ W := by
  classical
  let T := {x : FullGrid (Fin n) N // keep x} × (L →+* ℂ) × Option (Fin n) × ρ
  have hs (a : T) : ∃ R W : ℝ, 0 < R ∧ 0 < W ∧
      ∀ v : Fin n → ℂ, ‖v‖ < R → ∃ z, sectionTube C c good a.2.1
        (gridBlock Q label a.1.val a.2.2.1) (C.coord a.2.2.2) v z ∧ ‖z‖ ≤ W := by
    obtain ⟨exp,h⟩ := he a.2.1
    exact sectionTube_exists C c good a.2.1 _ (hm a.1.val a.1.property a.2.2.1)
      (C.coord a.2.2.2) exp h
  choose R W hR hW hsum using hs
  obtain ⟨r,B,hr,h1,hB,h⟩ := finiteTubeBounds R W hR
  refine ⟨r,B,hr,h1,hB,?_⟩
  intro x hx ψ j u w hw
  let a : T := (⟨x,hx⟩,ψ,j,u)
  obtain ⟨z,hz,hb⟩ := hsum a w (hw.trans_lt (h a).1)
  exact ⟨z,hz,hb.trans (h a).2⟩

end Q484.Readout

