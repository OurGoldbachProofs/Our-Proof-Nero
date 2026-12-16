import Q484.Mixed.ComplexDivision
import Q484.Mixed.Selected
import Q484.Mixed.BoundedSequence
import Q484.Main.SelectedGrid

namespace Q484.Mixed
open Q484.Division NumberField
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  [NumberField K] [IsGalois K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]

theorem mixed_arbitrary_tower (milne : A.MilneFiniteFlat)
    {c : ℕ} (hc : 0 < c) (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b : T → Kˣ) (hb : ∀ i, b i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k : ℕ) (hk : 0 < k) (units : R.2.toMul = fun i => (a i / b i) ^ k)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) L (E.project _ R.1) S)
    (hFW : ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] (T : Finset ℕ),
      fwDifferentBound K M T)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : I ⊕ T → ℂ)
    (hu : complexProductExp expE u =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R))
    (cd : SchemeRemond E T R c L)
    (N : ℕ → ℕ) (hN : ∀ᶠ r in atTop, 0 < N r) :
    let e := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    ∃ W : Finset ℕ, (∀ q ∈ W, Nat.Prime q) ∧ ∃ F : ℕ → IntermediateField K L,
    ∃ _nf : ∀ r, NumberField (F r), (∀ r, FiniteDimensional K (F r)) ∧
      (∀ r, Normal K (F r)) ∧ ∃ Q : ∀ r, vectorPoints E T (F r),
    ∀ᶠ r in atTop, Module.finrank K (F r) ≤ N r ^ e ∧
    unramifiedOutside K (F r) (W ∪ (N r).primeFactors) ∧
    (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
      divisionBoundConstant K W * (N r : ℝ) ^ (e + 1) ∧
    N r • Q r = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T (F r) L (Q r)) = complexProductExp expE ((N r : ℂ)⁻¹ • u) ∧
    (∀ t : Lˣ, t ^ N r = 1 → ∃ a₀ : (F r)ˣ,
      Units.map (algebraMap (F r) L).toMonoidHom a₀ = t) ∧
    0 < N r ∧ ∀ [NeZero (N r)],
    letI := vectorAction E T (F r)
    ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N r), c.Coprime ℓ →
      ∀ w : I ⊕ T → ℤ, ∃ g : F r ≃ₐ[K] F r, ∀ m : ℕ,
      ∀ z : (Fin m → Letter (I ⊕ T)) → ZMod ℓ,
        galOrdered hd label hi ho (Q r) hf m g z =
          ((intTensorShear m w).map (Int.castRingHom (ZMod ℓ))).mulVec z := by
  intro e
  obtain ⟨W, hw, F, nf, hF, hn, Q, hQ⟩ :=
    bounded_sequence L E R milne S hS hgood hFW expE onto ker N hN
  letI : ∀ r, Normal K (F r) := hn
  obtain ⟨r₀, hr⟩ := eventually_atTop.mp (hN.and hQ)
  have adjust (r : ℕ) (h : r₀ ≤ r) :=
    letI : NeZero (N r) := ⟨(hr r h).1.ne'⟩
    complex_division E (F r) milne R expE u hu (Q r)
      (hr r h).2.2.2.2.1 (hr r h).2.2.2.2.2.1 (hr r h).2.2.2.2.2.2
  choose! Q' hQ' using adjust
  refine ⟨W, hw, F, nf, hF, hn, Q', ?_⟩
  filter_upwards [hN, hQ, eventually_ge_atTop r₀] with r hp hq hge
  obtain ⟨hd, hun, hdisc, _, he, hμ⟩ := hq
  obtain ⟨eq, val⟩ := hQ' r hge
  refine ⟨hd, hun, hdisc, eq, val, hμ, hp, ?_⟩
  intro inst
  exact mixed_galois E T I R (Q' r) eq dense tors powers a b hb hind k hk units expE onto ker
    (towerPoints K L ℂ E.total) (complexTower_injective L E) (complex_torsion_of_milne L E milne _ hp)
    (algebraMap L ℂ) he hμ cd

end Q484.Mixed
