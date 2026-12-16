import Q484.SignedFull.FiniteTests

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance jointCMPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 5000000
theorem cm_arbitrary_marks {I : Type} {ι : I → Type}
    [∀ i, Fintype (ι i)]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (hP : LinearIndependent ℚ (fun a : Σ i, ι i => rationalTensor E'.toAffine.Point
      ((D a.1).isog.φ (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2)))))
    (tests : ∀ s : Finset I, ∃ _order : LinearOrder (Σ i : ↥s, ι i.val),
      letI := _order
      letI := Fintype.ofFinite (Col (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val)))
      CMFiniteTests (ι := fun i : ↥s => ι i.val) (fun i => W i.val) p K F E'
        (fun i => D i.val) g hg ha' h1' h3' (fun i => v i.val))
    (H : ∀ i, Sym2 (ι i) → K)
    (hH : ∀ i a c, H i s(a,c) = heightPolar ((D i).result g hg ha' h1' h3').height (v i a) (v i c)) :
    AlgebraicIndependent F (fun a : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (((D a.1).result g hg ha' h1' h3').q ∘ v a.1) (H a.1) a.2) := by
  apply cm_finite_blocks
  intro s
  obtain ⟨order,data⟩ := tests s
  letI := order
  letI := Fintype.ofFinite (Col (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val)))
  let e : (Σ i : ↥s, ι i.val) → (Σ i, ι i) := fun a => ⟨a.1.val,a.2⟩
  have he : Function.Injective e := by
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ eq
    change (⟨i,a⟩ : Σ i, ι i) = ⟨j,b⟩ at eq
    cases eq
    rfl
  exact cm_finite_test_marks (ι := fun i : ↥s => ι i.val) (fun i => W i.val) p K F E'
    (fun i => D i.val) g hg ha' h1' h3' (fun i => v i.val) (hP.comp e he) data
    (fun i => H i.val) (fun i => hH i.val)

#print axioms cm_arbitrary_marks
end Q484.Signed
