import Q484.Readout.ArchBadRows
import Q484.Readout.ArchRelabel
import Q484.Readout.ArchRowHeight

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry

variable {K L V : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    [AddCommGroup V] [Module ℂ V] {A : AbelianVariety K} {E : VectorExtension A}
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    {n N : ℕ} [NeZero N]

set_option maxHeartbeats 1400000 in
theorem archPlaceRows (C : RegularChart E.total base ρ)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (exp : V →+ fieldRows E.total ℂ) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (P : E.points) (mark : V)
    (hm : exp mark = restrictPoints E.total (fieldPointArrow K ℂ) P)
    (R W : ℝ)
    (h : ∀ t : Fin N, ∃ bad : Finset (Fin n → ZMod N),
      bad.card * ⌊R⌋₊ ^ 40 ≤ Nat.card (Fin n → ZMod N) ∧
      ∀ y, y ∉ bad → ∀ u, ‖sectionAt C (C.coord u)
        (exp (((t.val : ℂ) / N) • mark) +
          periodValue (exp.comp period.toLinearMap.toAddMonoidHom) N y)‖ ≤ W)
    (ψ : L →ₐ[K] ℂ) (Q : fieldRows E.total L)
    (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hQ : N • Q = restrictPoints E.total (fieldPointArrow K L) P)
    (hi : Function.Injective label) :
    ∃ bad : Fin N → Finset (Fin n → ZMod N),
      (∀ t, (bad t).card * ⌊R⌋₊ ^ 40 ≤ Nat.card (Fin n → ZMod N)) ∧
      ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad x.1 → (∀ j, x.2.2 j ∉ bad 0) →
        rowHeight C Q label x ψ.toRingHom ≤ max 2 W := by
  classical
  have hq : N • archPoints E ψ Q = exp mark := by
    rw [← map_nsmul, hQ, archPoints_restrict, hm]
  obtain ⟨grid, he⟩ := archRelabel period exp onto ker (archPoints E ψ Q) mark hq
    ((archPoints E ψ).comp label) ((archPoints_injective E ψ).comp hi)
  choose bad hb hg using h
  obtain ⟨b, hc, hgood⟩ := archBadGridBlock (archPoints E ψ Q) ((archPoints E ψ).comp label)
    (fun t y => exp (((t.val : ℂ) / N) • mark) +
      periodValue (exp.comp period.toLinearMap.toAddMonoidHom) N y) grid he bad
    (fun p => ∀ u, ‖sectionAt C (C.coord u) p‖ ≤ W) hg
  refine ⟨b, fun t => by rw [hc]; exact hb t, ?_⟩
  intro x hx hj
  apply archRowHeight C Q label x ψ (le_max_left _ _)
  intro j u
  refine le_trans ?_ (le_max_right _ _)
  have hjj := hgood x hx hj j u
  cases j <;> simpa only [gridBlock, map_add, map_nsmul, AddMonoidHom.comp_apply]
    using hjj

end Q484.Readout

