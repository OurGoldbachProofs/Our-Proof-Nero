import Q484.AddChange.SectionArch
import Q484.AddChange.SectionIdeal
import Q484.AddChange.LetterSum
import Q484.AddChange.IdealEnvelope
import Q484.Readout.RowFiniteIdeal

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.AddChange
open Q484.Geometry Q484.Readout Q484.Local Q484.Smooth Q484.Spread Q484.TangentBase
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

noncomputable def sectionCost (a b m J : ℕ) (M H : ℝ) : ℝ :=
  ((1 + (a : ℝ) * J) * H + J * Real.log (b : ℝ) + J * Real.log (J : ℝ)) +
  (J * Real.log M + (1 + (J : ℝ) * m) * H)

theorem sectionEnvelope {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (F : Fin n → ρ → MvPolynomial ρ K)
      (_ : ∀ i j, MvPolynomial.aeval C.coord (F i j) = D i (C.coord j)),
    ∃ (a b m : ℕ) (M : ℝ), 0 < b ∧ 1 ≤ M ∧
    ∀ {L X : Type} [Field L] [NumberField L] [Algebra K L]
      (y : X → fieldRows E.total L)
      (hy : ∀ x, (y x).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
      {H : ℝ}, jointEnvelope (K := L)
        (fun z => ∃ x u, sectionValue C.U (C.coord u) (y x).toMul.left (hy x) = z) H →
      ∀ J : ℕ, jointEnvelope (K := L)
        (fun z => ∃ xu : X × ρ, ∃ k : Fin n → ℕ, (∑ i, k i) ≤ J ∧
          sectionJet C (fun i => D i) (y xu.1) (hy xu.1) (C.coord xu.2) k = z)
        (sectionCost a b m J M H) := by
  letI := (sectionConstants C).toAlgebra
  dsimp only
  intro D F hF
  obtain ⟨a,b,hb,hfinite⟩ := section_ideal (E := E) C D F hF
  obtain ⟨m,M,hM,hcomplex⟩ := sectionArch (E := E) C D F hF
  refine ⟨a,b,m,M,hb,hM,?_⟩
  intro L X _ _ _ y hy H h J
  obtain ⟨f,w,hf,hw,hf',hw',hc⟩ := h
  obtain ⟨I,hI,hi,hd⟩ := rowFiniteIdeal f w hf hw hc
  obtain ⟨hn,hc'⟩ := letterIdeal_bounds hI hi 0 1 a b J hb
  have h0 : coefficientCost ∅ (fun _ : FinitePlace L => 0) w ≤ H := by
    simpa only [coefficientCost, Finset.sum_empty] using hc ∅
  have h1 := letterSum w h0 (J * Real.log M) (1 + (J : ℝ) * m) (by positivity)
  let B := fun v => J * Real.log M + (1 + (J : ℝ) * m) * w v
  have hB (v : InfinitePlace L) : 0 ≤ B v :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hM))
      (mul_nonneg (by positivity) (hw v))
  refine (ideal_joint_envelope _ hn _ ?_ B hB ?_).mono (fun _ h => h) ?_
  · rintro _ ⟨⟨x,u⟩,k,hk,rfl⟩
    exact hfinite (y x) (hy x) I
      (fun j => hd _ (fun v => hf' v _ ⟨x,j,rfl⟩)) J u k hk
  · rintro v _ ⟨⟨x,u⟩,k,hk,rfl⟩
    exact hcomplex (y x) (hy x) v.embedding (hw v)
      (fun j => hw' v _ ⟨x,j,rfl⟩) J u k hk
  · simpa only [sectionCost, Nat.cast_zero, Nat.cast_one, zero_mul, zero_add] using
      add_le_add hc' h1

end Q484.AddChange
