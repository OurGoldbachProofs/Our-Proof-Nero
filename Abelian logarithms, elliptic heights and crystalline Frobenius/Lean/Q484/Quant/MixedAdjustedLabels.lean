import Q484.Quant.MixedLabelSequence
import Q484.Mixed.ComplexDivision

open Q484.Geometry Q484.Readout Q484.Division CategoryTheory NumberField Filter
open scoped CategoryTheory.MonObj

namespace Q484.Quant
open Q484.Mixed

set_option maxHeartbeats 1600000 in
theorem mixed_adjusted_labels {K T I : Type} [Field K] [NumberField K] [Fintype T] [Fintype I]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (R : E.points × Additive (T → Kˣ)) (milne : A.MilneFiniteFlat)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) Ω (E.project _ R.1) S)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : I ⊕ T → ℂ) (hu : complexProductExp expE u =
      vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorMarked E T R))
    (N : ℕ → ℕ) (hN : ∀ᶠ r in atTop, 0 < N r) :
    let d := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    ∃ B : Finset ℕ, (∀ q ∈ B, Nat.Prime q) ∧
    ∃ F : ℕ → IntermediateField K Ω,
    ∃ (_nf : ∀ r, NumberField (F r)) (_fin : ∀ r, FiniteDimensional K (F r))
      (_norm : ∀ r, Normal K (F r)) (_enum : ∀ r, Fintype (F r ≃ₐ[K] F r)),
    ∃ Q : ∀ r, vectorPoints E T (F r),
    ∃ label : ∀ r, (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
    ∀ᶠ r in atTop,
      Module.finrank K (F r) ≤ N r ^ d ∧ unramifiedOutside K (F r) (B ∪ (N r).primeFactors) ∧
      (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
        divisionBoundConstant K B * (N r : ℝ) ^ (d + 1) ∧
      vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E T (F r) Ω (Q r)) = complexProductExp expE ((N r : ℂ)⁻¹ • u) ∧
      (∀ v, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E T (F r) Ω (label r v)) = periodValue (complexProductExp expE) (N r) v) ∧
      N r • Q r = vectorMarked E T R ∧ Function.Injective (label r) ∧
      ∀ t : vectorPoints E T (F r), N r • t = 0 → ∃ v, label r v = t := by
  classical
  intro d
  obtain ⟨B,hb,F,nf,hf,hn,Q,hq⟩ :=
    mixed_label_sequence Ω E R milne S hS hgood hFW expE onto ker N hN
  letI : ∀ r, FiniteDimensional K (F r) := hf
  letI : ∀ r, Normal K (F r) := hn
  let enum : ∀ r, Fintype (F r ≃ₐ[K] F r) := fun _ => Fintype.ofFinite _
  obtain ⟨r₀,hr⟩ := eventually_atTop.mp hq
  have labels (r : ℕ) (h : r₀ ≤ r) :=
    letI : NeZero (N r) := ⟨(hr r h).2.2.2.2.1.ne'⟩
    (hr r h).2.2.2.2.2
  choose! label hl using labels
  let k := vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
  have ki : Function.Injective k := vectorEmbedding_injective E T _ _ (complexTower_injective Ω E)
  have adjust (r : ℕ) (h : r₀ ≤ r) :
      ∃ P : vectorPoints E T (F r), N r • P = vectorMarked E T R ∧
        k (vectorTower E T (F r) Ω P) = complexProductExp expE ((N r : ℂ)⁻¹ • u) := by
    letI : NeZero (N r) := ⟨(hr r h).2.2.2.2.1.ne'⟩
    let j := k.comp (vectorTower E T (F r) Ω)
    have cover : ∀ t, N r • t = 0 → ∃ a, j a = t := by
      intro t ht
      obtain ⟨v,hv⟩ := periodMap_surjective (complexProductExp (T := T) expE)
        (complexProductExp_ker expE ker) (N r) (complexProductExp_onto expE onto) t ht
      exact ⟨label r v, ((hl r h).2.2 v).trans hv⟩
    have eq := (hr r h).2.2.2.1
    have hx : N r • j (Q r) = complexProductExp expE u := by
      rw [← map_nsmul, eq, hu]
      exact congrArg k (vectorTower_marked E T (F r) Ω R)
    obtain ⟨P,hp,hP⟩ := choose_period_division j (ki.comp (vectorTower_injective E T (F r) Ω))
      cover (complexProductExp expE) u (Q r) hx
    exact ⟨P,hp.trans eq,hP⟩
  choose! P hP using adjust
  refine ⟨B,hb,F,nf,hf,hn,enum,P,label,?_⟩
  filter_upwards [eventually_ge_atTop r₀] with r h
  obtain ⟨hd,hun,hdisc,_⟩ := hr r h
  exact ⟨hd,hun,hdisc,(hP r h).2,(hl r h).2.2,(hP r h).1,(hl r h).1,(hl r h).2.1⟩

end Q484.Quant
