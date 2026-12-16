import Q484.MixedFull.SelectedTower
import Q484.MixedFull.DenseModuli
namespace Q484.Mixed
open Q484.Division NumberField
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  [NumberField K] [IsGalois K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
theorem selected_graph_tower (milne : A.MilneFiniteFlat)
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
    {κ : Type} [Fintype κ] [DecidableEq κ] {e₀ : κ} {x : κ → ℂ}
    {G : Set (κ → ℤ)} {n p b₀ d₀ : ℕ} (hb₀ : 0 < b₀) {j q : ℕ → ℕ}
    (hs : ∀ᶠ r in atTop, Q484.General.DenseSelectedAt e₀ x G n p b₀ d₀ r (j r) (q r)
      (primeWindowSet (window b₀ r (j r)))) :
    let rows := fun r => Q484.General.stageSystem x G d₀ (level b₀ d₀) (cutoff b₀) r (j r)
    let P := fun r => primeWindowSet (window b₀ r (j r))
    let N := fun r => (sampledIndex (rows r) (P r) (q r)) ^ n
    let e := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    ∃ W : Finset ℕ, (∀ q ∈ W, Nat.Prime q) ∧ ∃ F : ℕ → IntermediateField K L,
    ∃ _nf : ∀ r, NumberField (F r), (∀ r, FiniteDimensional K (F r)) ∧
      (∀ r, Normal K (F r)) ∧ ∃ Q : ∀ r, vectorPoints E T (F r),
    ∃ ρ : ∀ r, ∀ ℓ : ↥(P r), (F r ≃ₐ[K] F r) →*
      (((Fin n → Fin d) → ZMod ℓ.val) ≃ₗ[ZMod ℓ.val] ((Fin n → Fin d) → ZMod ℓ.val)),
    (∀ w : I ⊕ T → ℤ, ∀ᶠ r in atTop, ∀ l : ↥(P r),
      ((D.map (MvPolynomial.eval w)).det : ZMod l.val) ≠ 0 →
      ∃ (σ₁ : F r ≃ₐ[K] F r) (M : Matrix (Fin d) (Fin d) (ZMod l.val)) (z : ZMod l.val),
        (D.map (MvPolynomial.eval w)).map (Int.castRingHom (ZMod l.val)) = z • M ∧
        ∀ v, ρ r l σ₁ v = (Q484.General.tensorMatrix n M).mulVec v) ∧
    ∃ g : ∀ r, (F r ≃ₐ[K] F r) → (Matrix (Fin d) (Fin d) (ZMod (N r)))ˣ,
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
    (∀ (hdv : ∀ l : ↥(P r), l.val ∣ N r), ∀ σ₁ l v,
      residueMap (Fin n → Fin d) (hdv l) (Q484.Tensor.tensorRelabel n (g r σ₁) v) =
        ρ r l σ₁ (residueMap _ (hdv l) v)) ∧
    letI := vectorAction E T (F r)
    ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r),
      ∀ σ₁, g r σ₁ = reindexUnit index (globalLetter label hi ho (Q r) hf σ₁) := by
  intro rows P N e
  obtain ⟨W,hw,F,nf,hF,hn,Q,ρ,data⟩ :=
    selected_residue_tower E T I milne hc R dense tors powers a b hb hind k hk units
      S hS hgood hFW expE onto ker u hu cd index hclear hb₀ hs
  letI : ∀ r, Normal K (F r) := hn
  refine ⟨W,hw,F,nf,hF,hn,Q,fun r l => ρ r l n,?_,?_⟩
  · intro w
    filter_upwards [data] with r hr
    obtain ⟨_,_,_,_,_,_,hp,labels⟩ := hr
    letI : NeZero (N r) := ⟨hp.ne'⟩
    letI := vectorAction E T (F r)
    obtain ⟨label,hl,hi,ho,hf,_,action⟩ := labels
    intro l _
    obtain ⟨_,_,_,orbit⟩ := action l
    obtain ⟨σ₁,M,z,hM,hv⟩ := orbit w
    exact ⟨σ₁,M,z,hM,hv n⟩
  refine choose_eventual_rep (Y := fun r => (F r ≃ₐ[K] F r) → (Matrix (Fin d) (Fin d) (ZMod (N r)))ˣ)
    (P := fun r g => Module.finrank K (F r) ≤ N r ^ e ∧
    unramifiedOutside K (F r) (W ∪ (N r).primeFactors) ∧
    (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
      divisionBoundConstant K W * (N r : ℝ) ^ (e + 1) ∧
    N r • Q r = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T (F r) L (Q r)) = complexProductExp expE ((N r : ℂ)⁻¹ • u) ∧
    (∀ t : Lˣ, t ^ N r = 1 → ∃ a₀ : (F r)ˣ,
      Units.map (algebraMap (F r) L).toMonoidHom a₀ = t) ∧
    0 < N r ∧ ∀ [NeZero (N r)],
    (∀ (hdv : ∀ l : ↥(P r), l.val ∣ N r), ∀ σ₁ l v,
      residueMap (Fin n → Fin d) (hdv l) (Q484.Tensor.tensorRelabel n (g σ₁) v) =
        ρ r l n σ₁ (residueMap _ (hdv l) v)) ∧
    letI := vectorAction E T (F r)
    ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r),
      ∀ σ₁, g σ₁ = reindexUnit index (globalLetter label hi ho (Q r) hf σ₁)) ?_
  filter_upwards [data] with r hr
  obtain ⟨hd,hun,hdisc,eq,val,hμ,hp,labels⟩ := hr
  letI : NeZero (N r) := ⟨hp.ne'⟩
  letI := vectorAction E T (F r)
  obtain ⟨label,hl,hi,ho,hf,_,action⟩ := labels
  refine ⟨fun σ₁ => reindexUnit index (globalLetter label hi ho (Q r) hf σ₁),
    hd,hun,hdisc,eq,val,hμ,hp,?_⟩
  intro inst
  refine ⟨?_,label,hl,hi,ho,hf,fun _ => rfl⟩
  intro hdv σ₁ l v
  obtain ⟨_,_,comm,_⟩ := action l
  exact comm n σ₁ v

end Q484.Mixed
