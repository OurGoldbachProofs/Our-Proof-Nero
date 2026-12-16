import Q484.MixedFull.ArbitraryTower
import Q484.MixedFull.RhoFin
import Q484.MixedFull.ShearFin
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

theorem mixed_fin_tower (milne : A.MilneFiniteFlat)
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
    {d den : ℕ} (index : Fin d ≃ Letter (I ⊕ T))
    {D : Matrix (Fin d) (Fin d) (MvPolynomial (I ⊕ T) ℤ)}
    (hclear : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) = den • shearFin index i j)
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
      ∀ w : I ⊕ T → ℤ, ∃ (g : F r ≃ₐ[K] F r) (M : Matrix (Fin d) (Fin d) (ZMod ℓ)) (z : ZMod ℓ),
      (D.map (MvPolynomial.eval w)).map (Int.castRingHom (ZMod ℓ)) = z • M ∧
      ∀ m : ℕ, ∀ v, rhoFin index m (galOrdered hd label hi ho (Q r) hf m) g v =
        (Q484.General.tensorMatrix m M).mulVec v := by
  intro e
  obtain ⟨W,hw,F,nf,hF,hn,Q,data⟩ := mixed_arbitrary_tower E T I milne hc R dense
    tors powers a b hb hind k hk units S hS hgood hFW expE onto ker u hu cd N hN
  letI : ∀ r, Normal K (F r) := hn
  refine ⟨W,hw,F,nf,hF,hn,Q,?_⟩
  filter_upwards [data] with r hr
  obtain ⟨hd,hun,hdisc,eq,val,hμ,hp,labels⟩ := hr
  refine ⟨hd,hun,hdisc,eq,val,hμ,hp,?_⟩
  intro inst
  letI := vectorAction E T (F r)
  obtain ⟨label,hl,hi,ho,hf,orbit⟩ := labels
  refine ⟨label,hl,hi,ho,hf,?_⟩
  intro ℓ _ hdv cop w
  obtain ⟨g,hg⟩ := orbit ℓ hdv cop w
  refine ⟨g,_,(den : ZMod ℓ),shearFin_mod index hclear w ℓ,?_⟩
  intro m v
  exact rhoFin_shear index m (galOrdered hdv label hi ho (Q r) hf m) g w (hg m) v

end Q484.Mixed

