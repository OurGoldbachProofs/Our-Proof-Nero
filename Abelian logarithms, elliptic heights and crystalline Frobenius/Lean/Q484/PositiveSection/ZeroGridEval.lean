import Q484.PositiveSection.ZeroJointEval
import Q484.PositiveSection.ZeroTupleCoord

open CategoryTheory AlgebraicGeometry NumberField Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.Division Q484.Local
set_option maxHeartbeats 2000000

theorem zeroGridEval {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    {J T : Type*} (P : J → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (d height : ℕ) (H B : ℝ) (hd : ∀ j, (P j).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ j a, (P j).coeff a = z) H)
    (recv : Finset (FinitePlace F))
    (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
    (good : T → FinitePlace F → FullGrid (Fin n) N → Prop)
    (ha : ∀ w x, arch w x → rowHeight C 0 label x w.embedding ≤ (N:ℝ)^height)
    (hb : ∀ t, ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ q, coefficientCost q g (fun _ => 0) ≤ B - Real.log N) ∧
      ∀ v ∉ recv, ∀ x, good t v x → ∀ (h : chartKeep C 0 label x) j u,
        v (sectionValue C.U (C.coord u) (gridBlock 0 label x j).toMul.left (h j)) ≤
          Real.exp (g v))
    (family : FullGrid (Fin n) N → F → Prop)
    (he : ∀ x z, family x z → z = 0 ∨
      ∃ j, MvPolynomial.eval (zeroTupleCoord C label x) (P j) = z) :
    ∃ (a : InfinitePlace F → ℝ) (f : T → FinitePlace F → ℝ),
      (∀ w, 0 ≤ a w) ∧ (∀ t v, 0 ≤ f t v) ∧
      (∀ t q, coefficientCost q (f t) a ≤ H + (B + height * Real.log N) * d +
        Real.log (((d : ℝ) + 1)^Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))) ∧
      (∀ w x, arch w x → ∀ z, family x z → ‖w.embedding z‖ ≤ Real.exp (a w)) ∧
      ∀ t v, v ∉ recv → ∀ x, good t v x → ∀ z, family x z → v z ≤ Real.exp (f t v) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have ha' (w : InfinitePlace F) (x) (hx : arch w x) (i) :
      ‖w.embedding (zeroTupleCoord C label x i)‖ ≤ Real.exp (height * Real.log N) := by
    rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hN)]
    exact (zeroTupleCoordArch C label x w.embedding i).trans (ha w x hx)
  have hb' (t : T) : ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ q, coefficientCost q g (fun _ => 0) ≤ B) ∧
      ∀ v x, (v ∉ recv ∧ good t v x) → ∀ i, v (zeroTupleCoord C label x i) ≤ Real.exp (g v) := by
    obtain ⟨g,hg,cc,hval⟩ := hb t
    obtain ⟨u,hu,cost,run⟩ := zeroTupleCoordOther C label recv (good t) g _ hg cc hval
    exact ⟨u,hu,fun q => by simpa only [sub_add_cancel] using cost q,
      fun v x h => run v h.1 x h.2⟩
  obtain ⟨a,f,h₁,h₂,h₃,h₄,h₅⟩ := zeroJointEval P d H (height * Real.log N) B hd hc
    (zeroTupleCoord C label) arch (fun t v x => v ∉ recv ∧ good t v x)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN)) ha' hb' family he
  exact ⟨a,f,h₁,h₂,h₃,h₄,fun t v hv x hx => h₅ t v x ⟨hv,hx⟩⟩

#print axioms zeroGridEval
end Q484.PositiveSection
