import Q484.Mixed.VectorTower
import Q484.Quant.DivisionSequence
import Q484.Readout.MarkedFields
import Q484.Readout.AnalyticRows

open Q484.Geometry Q484.Readout Q484.Division CategoryTheory NumberField Filter
open scoped CategoryTheory.MonObj

namespace Q484.Quant
open Q484.Mixed

theorem labelled_division_sequence {K I : Type} [Field K] [NumberField K] [Fintype I]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (R : E.points) (milne : A.MilneFiniteFlat)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) Ω (E.project _ R) S)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (v : I → ℂ) (hv : expE v = restrictPoints E.total (fieldPointArrow K ℂ) R)
    (N : ℕ → ℕ) (hN : ∀ᶠ r in atTop, 0 < N r) :
    let d := Fintype.card I ^ 2 + Fintype.card I + 1
    ∃ B : Finset ℕ, (∀ q ∈ B, Nat.Prime q) ∧
    ∃ F : ℕ → IntermediateField K Ω, ∃ _nf : ∀ r, NumberField (F r),
      (∀ r, FiniteDimensional K (F r)) ∧ (∀ r, Normal K (F r)) ∧
      ∃ Q : ∀ r, fieldRows E.total (F r),
      ∃ label : ∀ r, (I → ZMod (N r)) →+ fieldRows E.total (F r), ∀ᶠ r in atTop,
        Module.finrank K (F r) ≤ N r ^ d ∧ unramifiedOutside K (F r) (B ∪ (N r).primeFactors) ∧
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
          divisionBoundConstant K B * (N r : ℝ) ^ (d + 1) ∧
        towerPoints K Ω ℂ E.total (towerPoints K (F r) Ω E.total (Q r)) =
          expE ((N r : ℂ)⁻¹ • v) ∧
        (∀ w, towerPoints K Ω ℂ E.total (towerPoints K (F r) Ω E.total (label r w)) =
          periodValue expE (N r) w) ∧
        N r • towerPoints K (F r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (F r), N r • t = 0 → ∃ w, label r w = t := by
  classical
  intro d
  obtain ⟨B,hB,F,nf,hfin,hn,Q,hQ⟩ :=
    bounded_division_sequence Ω E R milne S hS hgood hFW expE onto ker N hN
  let k := towerPoints K Ω ℂ E.total
  have ki := complexTower_injective Ω E
  obtain ⟨label,hl⟩ := period_choices E N (fun r => ↥(F r)) k ki
    (LinearEquiv.refl ℂ (I → ℂ)) expE onto ker
    ((hN.and hQ).mono fun r h => ⟨h.1,h.2.2.2.2.2.1,complex_torsion_of_milne Ω E milne _ h.1⟩)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hN.and hQ)
  have adjust (r : ℕ) (hr : a ≤ r) :
      ∃ P : fieldRows E.total (F r), N r • P = N r • Q r ∧
        k (towerPoints K (F r) Ω E.total P) = expE ((N r : ℂ)⁻¹ • v) := by
    letI : NeZero (N r) := ⟨(ha r hr).1.ne'⟩
    let j := towerPoints K (F r) Ω E.total
    refine choose_period_division (k.comp j) (ki.comp (towerPoints_injective K (F r) Ω E.total)) ?_ expE v (Q r) ?_
    · intro t ht
      obtain ⟨y,hy⟩ := complex_torsion_of_milne Ω E milne _ (ha r hr).1 t ht
      have hy' : N r • y = 0 := ki (by rw [map_nsmul,hy,ht,map_zero])
      obtain ⟨x,hx⟩ := (ha r hr).2.2.2.2.2.1 y hy'
      exact ⟨x,(congrArg k hx).trans hy⟩
    · rw [← map_nsmul, (ha r hr).2.2.2.2.1,hv]
      change k (towerPoints K (F r) Ω E.total
        (restrictPoints E.total (fieldPointArrow K (F r)) R)) = _
      have h := congrArg Prod.fst (vectorTower_marked E Empty (F r) Ω (R,0))
      change towerPoints K (F r) Ω E.total (restrictPoints E.total (fieldPointArrow K (F r)) R) =
        restrictPoints E.total (fieldPointArrow K Ω) R at h
      rw [h]
      exact complexTower_extend Ω E R
  choose! P hP using adjust
  refine ⟨B,hB,F,nf,hfin,hn,P,label,?_⟩
  filter_upwards [hl,hQ,eventually_ge_atTop a] with r hr hq hge
  refine ⟨hq.1,hq.2.1,hq.2.2.1,(hP r hge).2,hr.1,?_,hr.2⟩
  rw [← map_nsmul,(hP r hge).1,hq.2.2.2.1]
  exact congrArg Prod.fst (vectorTower_marked E Empty (F r) Ω (R,0))

end Q484.Quant

