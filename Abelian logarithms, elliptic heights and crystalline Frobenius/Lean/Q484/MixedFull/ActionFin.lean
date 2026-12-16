import Q484.MixedFull.ShearFin
import Q484.MixedFull.Translate
import Q484.MixedFull.RhoFin
namespace Q484.Mixed
open Q484.Main Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj
variable {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [DecidableEq I] [DecidableEq T] [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  {C : Type*} [AddCommGroup C]

set_option maxHeartbeats 2500000 in
theorem actionFin
    {N c : ℕ} [NeZero N]
    (R : E.points × Additive (T → Kˣ))
    (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (u : Kˣ) (a : T → Kˣ) (hind : independentModP u a)
    (e k : ℕ) (he : 0 < e) (hk : 0 < k) (r : T → ℤ)
    (units : R.2.toMul = fun i => (a i ^ e / u ^ r i) ^ k)
    (expE : (I → ℂ) →+ C) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (kinjE : Function.Injective kE)
    (algebraicE : ∀ z, N • z = 0 → ∃ x, kE x = z)
    (σ : L →+* ℂ)
    (label : (I ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T kE σ (vectorTower E T F L (label w)) =
        periodValue (complexProductExp expE) N w)
    (cd : SchemeRemond E T R c L)
    {d den : ℕ} (index : Fin d ≃ Letter (I ⊕ T))
    {D : Matrix (Fin d) (Fin d) (MvPolynomial (I ⊕ T) ℤ)}
    (hclear : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) = den • shearFin index i j)
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N) (hc : c.Coprime ℓ)
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (w : I ⊕ T → ℤ) :
    letI := vectorAction E T F
    ∃ g : F ≃ₐ[K] F, ∃ M : Matrix (Fin d) (Fin d) (ZMod ℓ),
      (D.map (MvPolynomial.eval w)).map (Int.castRingHom (ZMod ℓ)) = (den : ZMod ℓ) • M ∧
      ∀ m : ℕ, ∀ v, rhoFin index m (galOrdered hd label hi ho Q hf m) g v =
        (Q484.General.tensorMatrix m M).mulVec v := by
  letI := vectorAction E T F
  obtain ⟨_, _, _, shift⟩ := translate_marked_parameters E T I R Q hQ dense u a hind
    e k he hk r units expE onto ker kE kinjE algebraicE σ label hlab cd
  obtain ⟨g, _, _, _, _, action⟩ := shift ℓ hd hc w
  refine ⟨g, _, shearFin_mod index hclear w ℓ, ?_⟩
  intro m v
  exact rhoFin_shear index m (galOrdered hd label hi ho Q hf m) g w (action m) v

set_option maxHeartbeats 2500000 in
theorem actionFin_witness
    {N c : ℕ} [NeZero N]
    (R : E.points × Additive (T → Kˣ))
    (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (u : Kˣ) (a : T → Kˣ) (hind : independentModP u a)
    (e k : ℕ) (he : 0 < e) (hk : 0 < k) (r : T → ℤ)
    (units : R.2.toMul = fun i => (a i ^ e / u ^ r i) ^ k)
    (expE : (I → ℂ) →+ C) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (kinjE : Function.Injective kE)
    (algebraicE : ∀ z, N • z = 0 → ∃ x, kE x = z)
    (σ : L →+* ℂ)
    (label : (I ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T kE σ (vectorTower E T F L (label w)) =
        periodValue (complexProductExp expE) N w)
    (cd : SchemeRemond E T R c L)
    {d den : ℕ} (index : Fin d ≃ Letter (I ⊕ T))
    {D : Matrix (Fin d) (Fin d) (MvPolynomial (I ⊕ T) ℤ)}
    (hclear : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) = den • shearFin index i j)
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N) (hc : c.Coprime ℓ)
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (w : I ⊕ T → ℤ) (m : ℕ) :
    letI := vectorAction E T F
    ∃ (g : F ≃ₐ[K] F) (M : Matrix (Fin d) (Fin d) (ZMod ℓ)) (z : ZMod ℓ),
      (D.map (MvPolynomial.eval w)).map (Int.castRingHom (ZMod ℓ)) = z • M ∧
      ∀ v, rhoFin index m (galOrdered hd label hi ho Q hf m) g v =
        (Q484.General.tensorMatrix m M).mulVec v := by
  letI := vectorAction E T F
  obtain ⟨g, M, hM, act⟩ := actionFin E T I R Q hQ dense u a hind
    e k he hk r units expE onto ker kE kinjE algebraicE σ label hlab cd
    index hclear ℓ hd hc hi ho hf w
  exact ⟨g, M, (den : ZMod ℓ), hM, act m⟩

end Q484.Mixed
