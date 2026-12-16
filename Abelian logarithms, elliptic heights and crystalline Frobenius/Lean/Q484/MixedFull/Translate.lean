import Q484.Mixed.Galois
import Q484.Mixed.Independence
namespace Q484.Mixed
open Q484.Main Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj
variable {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [DecidableEq I] [DecidableEq T] [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  {C : Type*} [AddCommGroup C]

set_option maxHeartbeats 1800000 in
theorem translate_marked_parameters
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
    (cd : SchemeRemond E T R c L) :
    letI := vectorAction E T F
    ∃ (hi : Function.Injective label)
        (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
        (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N), c.Coprime ℓ →
      ∀ w : I ⊕ T → ℤ, ∃ g : F ≃ₐ[K] F, ∃ v : I ⊕ T → ZMod N,
        (∀ i, ZMod.castHom hd (ZMod ℓ) (v i) = (w i : ZMod ℓ)) ∧
        (∀ t, N • t = 0 → vectorAct E T g t = t) ∧
        (∀ (x : ℕ) b, vectorAct E T g (x • Q + label b) = x • Q + label (b + x • v)) ∧
        ∀ m : ℕ, ∀ z : (Fin m → Letter (I ⊕ T)) → ZMod ℓ,
          galOrdered hd label hi ho Q hf m g z =
            ((intTensorShear m w).map (Int.castRingHom (ZMod ℓ))).mulVec z := by
  letI := vectorAction E T F
  have ind : independentModP u (fun i => a i ^ e) := by
    intro m n hn j h
    apply hind m (e*n) (Nat.mul_pos he hn) j
    rw [pow_mul, ← Finset.prod_pow]
    have commute (i : T) : (a i ^ m i) ^ e = (a i ^ e) ^ m i := by
      simp only [← zpow_natCast, ← zpow_mul, mul_comm (m i) (e : ℤ)]
    simp only [commute]
    exact h
  have hQ' : N • vectorTower E T F L Q = vectorMarked E T R := by
    rw [← map_nsmul, hQ, vectorTower_marked]
  obtain ⟨f, hinj, hp, full, orbit⟩ :=
    mixed_grid E T I R _ hQ' dense ⊥ (Subgroup.zpowers u)
      (fun i => a i ^ e) (fun i => u ^ r i)
      (fun i => Subgroup.mem_zpowers_iff.mpr ⟨r i, rfl⟩)
      ((independentModP_iff _ _).mp ind) k hk units
      expE onto ker kE kinjE algebraicE σ cd
  have liftLabel (b) : vectorTower E T F L (label b) = f b :=
    vectorEmbedding_injective E T kE σ kinjE ((hlab b).trans (hp b).symm)
  have inj := vectorTower_injective E T F L
  have hi : Function.Injective label := by
    intro b d h
    apply hinj
    rw [← liftLabel, ← liftLabel, h]
  have ho : ∀ y, N • y = 0 → ∃ b, label b = y := by
    intro y hy
    obtain ⟨b, hb⟩ := full (vectorTower E T F L y) (by rw [← map_nsmul, hy, map_zero])
    exact ⟨b, inj ((liftLabel b).trans hb)⟩
  have hf (g : F ≃ₐ[K] F) : vectorAct E T g (N • Q) = N • Q := by
    rw [hQ, vectorAct_marked]
  refine ⟨hi, ho, hf, ?_⟩
  intro ℓ _ hd hc w
  obtain ⟨τ, v, action⟩ := orbit ℓ hd hc (fun i => (w i : ZMod ℓ))
  let g := τ.restrictNormal F
  have row (x : ℕ) b : vectorAct E T g (x • Q + label b) = x • Q + label (b + x • v) := by
    apply inj
    dsimp only [g]
    rw [vectorTower_act]
    simp only [map_add (vectorTower E T F L), map_nsmul (vectorTower E T F L), liftLabel]
    exact (action x b 0).1
  have fixed (w : I ⊕ T → ZMod N) : vectorAct E T g (label w) = label w := by
    simpa using row 0 w
  have move : vectorAct E T g Q - Q = label v := by
    rw [sub_eq_iff_eq_add, add_comm]
    simpa using row 1 0
  have red : (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = fun i => (w i : ZMod ℓ) := by
    have h := (action 1 0 0).2.2
    unfold residueRow at h
    rw [coordinateShear_apply] at h
    have e := congrArg Prod.snd (blockCoordinates.injective h)
    funext i
    simpa using congrFun (congrArg Prod.fst e) i
  refine ⟨g, v, congrFun red, ?_, row, ?_⟩
  · intro t ht
    obtain ⟨b, rfl⟩ := ho t ht
    exact fixed b
  · exact galOrdered_shear hd label hi ho Q hf g v fixed move w red

end Q484.Mixed
