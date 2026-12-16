import Q484.Geometry.PullIndependent

open CategoryTheory AlgebraicGeometry
namespace Q484.Geometry

variable {K : Type} [Field K]

private theorem lift_at_point {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : φ.FormallySmooth) (x : S →+* K)
    (d : R →+ K) (hd : ∀ a b, d (a*b) = x (φ a) * d b + x (φ b) * d a)
    (hd1 : d 1 = 0) :
    ∃ w : S →+ K, (∀ a b, w (a*b) = x a * w b + x b * w a) ∧
      ∀ a, w (φ a) = d a := by
  let t : R →+* TrivSqZeroExt K K :=
    { toFun := fun a => ⟨x (φ a), d a⟩
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp [hd1]
      map_add' := by intros; ext <;> simp <;> rfl
      map_mul' := by
        intro a b
        ext
        · simp; rfl
        · change d (a*b) = x (φ a) * d b + d a * x (φ b)
          rw [hd, mul_comm (d a)] }
  let := φ.toAlgebra
  let := t.toAlgebra
  let := (x.comp φ).toAlgebra
  have : Algebra.FormallySmooth R S := hφ
  let u : S →ₐ[R] K := { x with commutes' := fun _ => rfl }
  let g : TrivSqZeroExt K K →ₐ[R] K :=
    { toFun := fun z => z.fst
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hg : Function.Surjective g := fun a => ⟨⟨a, 0⟩, rfl⟩
  have hn : IsNilpotent (RingHom.ker g.toRingHom) := by
    refine ⟨2, ?_⟩
    change (RingHom.ker g.toRingHom : Ideal (TrivSqZeroExt K K)) ^ 2 = ⊥
    refine (pow_two (RingHom.ker g.toRingHom : Ideal (TrivSqZeroExt K K))).trans ?_
    apply le_antisymm _ bot_le
    apply Ideal.mul_le.mpr
    intro a ha b hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    change a * b = 0
    ext
    · change a.fst * b.fst = 0
      rw [ha, zero_mul]
    · change a.fst * b.snd + a.snd * b.fst = 0
      rw [ha, hb, zero_mul, mul_zero, add_zero]
  let l := Algebra.FormallySmooth.liftOfSurjective u g hg hn
  have hl (a : S) : (l a).fst = x a :=
    Algebra.FormallySmooth.liftOfSurjective_apply u g hg hn a
  let w : S →+ K :=
    { toFun := fun a => (l a).snd
      map_zero' := by simp
      map_add' := by intros; simp }
  refine ⟨w, ?_, ?_⟩
  · intro a b
    change (l (a*b)).snd = x a * (l b).snd + x b * (l a).snd
    rw [map_mul]
    change (l a).fst * (l b).snd + (l a).snd * (l b).fst = _
    rw [hl, hl, mul_comm (l a).snd]
  · intro a
    exact congrArg TrivSqZeroExt.snd (l.commutes a)

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

theorem tangentSurjectiveAt_of_formallySmooth
    {X Y : Over (Spec (.of K))} (f : X ⟶ Y) (x : fieldSource K ⟶ X)
    (hs : (f.left.stalkMap (pointSupport X x)).hom.FormallySmooth)
    (hc : ∀ k, f.left.stalkMap (pointSupport X x) (Lie.constants Y (x ≫ f) k) =
      Lie.constants X x k)
    (ha : ∀ a, Lie.augmentation X x (f.left.stalkMap (pointSupport X x) a) =
      Lie.augmentation Y (x ≫ f) a)
    (hk : ∀ k, Lie.augmentation Y (x ≫ f) (Lie.constants Y (x ≫ f) k) = k) :
    tangentSurjectiveAt f x := by
  intro v
  let d : Derivation K (Lie.localRing Y (x ≫ f)) K := v
  obtain ⟨w, hw, he⟩ := lift_at_point (f.left.stalkMap (pointSupport X x)).hom
    hs (Lie.augmentation X x) d.toLinearMap.toAddMonoidHom (by
      intro a b
      change d (a*b) = Lie.augmentation X x (f.left.stalkMap (pointSupport X x) a) * d b +
        Lie.augmentation X x (f.left.stalkMap (pointSupport X x) b) * d a
      rw [ha, ha]
      exact d.leibniz a b) d.map_one_eq_zero
  have hconst (k : K) : w (Lie.constants X x k) = 0 := by
    rw [← hc]
    exact (he _).trans (d.map_algebraMap k)
  let W : Derivation K (Lie.localRing X x) K :=
    { toLinearMap :=
        { w with
          map_smul' := by
            intro k a
            change w (Lie.constants X x k * a) = k * w a
            rw [hw, hconst, mul_zero, add_zero, ← hc]
            exact congrArg (fun t : K => t * w a)
              ((ha (Lie.constants Y (x ≫ f) k)).trans (hk k)) }
      map_one_eq_zero' := by simpa using hconst 1
      leibniz' := hw }
  exact ⟨W, he⟩

end Q484.Geometry
