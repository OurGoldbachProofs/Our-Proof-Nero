import Q484.Geometry.Augmentation
import Mathlib

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.TangentBase
noncomputable section

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}

private def projected (φ : Lie.localRing A e →+* DualNumber L)
    (hf : ∀ a, (φ a).fst = algebraMap K L (Lie.augmentation A e a))
    (hc : ∀ k, φ (Lie.constants A e k) = TrivSqZeroExt.inl (algebraMap K L k))
    (p : Module.Dual K L) : Derivation K (Lie.localRing A e) K where
  toFun a := p (φ a).snd
  map_add' a b := by rw [map_add, TrivSqZeroExt.snd_add, map_add]
  map_smul' k a := by
    change p (φ (Lie.constants A e k * a)).snd = k • p (φ a).snd
    rw [map_mul, hc]
    change p (algebraMap K L k * (φ a).snd + 0 * (φ a).fst) = _
    rw [zero_mul, add_zero, ← Algebra.smul_def, map_smul]
  map_one_eq_zero' := by
    change p (φ 1).snd = 0
    rw [map_one]
    exact map_zero p
  leibniz' a b := by
    change p (φ (a*b)).snd = Lie.augmentation A e a * p (φ b).snd +
      Lie.augmentation A e b * p (φ a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hf, hf]
    change p (algebraMap K L (Lie.augmentation A e a) * (φ b).snd +
      (φ a).snd * algebraMap K L (Lie.augmentation A e b)) = _
    rw [mul_comm (φ a).snd, map_add, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul, map_smul]
    rfl

variable {ι : Type*} (x : ι → Lie.localRing A e)
    (hx : Function.Bijective (fun v : lieSpace A e => fun i => Lie.eval A e v (x i)))

include hx in
theorem dual_ext (φ ψ : Lie.localRing A e →+* DualNumber L)
    (hf : ∀ a, (φ a).fst = algebraMap K L (Lie.augmentation A e a))
    (hc : ∀ k, φ (Lie.constants A e k) = TrivSqZeroExt.inl (algebraMap K L k))
    (hg : ∀ a, (ψ a).fst = algebraMap K L (Lie.augmentation A e a))
    (hd : ∀ k, ψ (Lie.constants A e k) = TrivSqZeroExt.inl (algebraMap K L k))
    (h : ∀ i, (φ (x i)).snd = (ψ (x i)).snd) : φ = ψ := by
  apply RingHom.ext
  intro a
  refine TrivSqZeroExt.ext ((hf a).trans (hg a).symm) ?_
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro p
  rw [map_sub, sub_eq_zero]
  let v : lieSpace A e := projected φ hf hc p
  let w : lieSpace A e := projected ψ hg hd p
  have hv : v = w := hx.1 (funext fun i => congrArg p (h i))
  change Lie.eval A e v a = Lie.eval A e w a
  rw [hv]

include hx in
theorem dual_exists [Fintype ι] (z : ι → L) :
    ∃ φ : Lie.localRing A e →+* DualNumber L,
      (∀ a, (φ a).fst = algebraMap K L (Lie.augmentation A e a)) ∧
      (∀ k, φ (Lie.constants A e k) = TrivSqZeroExt.inl (algebraMap K L k)) ∧
      ∀ i, (φ (x i)).snd = z i := by
  classical
  choose v hv using fun i : ι => hx.2 (fun j => if i = j then 1 else 0)
  let d (i : ι) : Derivation K (Lie.localRing A e) K := v i
  have dx (i j : ι) : d i (x j) = if i = j then 1 else 0 := congrFun (hv i) j
  let b := (algebraMap K L).comp (Lie.augmentation A e)
  let D (a : Lie.localRing A e) := ∑ i, algebraMap K L (d i a) * z i
  have hmul (a c : Lie.localRing A e) : D (a*c) = b a * D c + D a * b c := by
    unfold D
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(d i).leibniz]
    change algebraMap K L (Lie.augmentation A e a * d i c + Lie.augmentation A e c * d i a)
      * z i = algebraMap K L (Lie.augmentation A e a) * _ +
      _ * algebraMap K L (Lie.augmentation A e c)
    rw [map_add, map_mul, map_mul]
    ring
  let φ : Lie.localRing A e →+* DualNumber L :=
    { toFun := fun a => (b a, D a)
      map_zero' := TrivSqZeroExt.ext (map_zero b) (show D 0 = 0 by simp [D])
      map_one' := TrivSqZeroExt.ext (map_one b)
        (show D 1 = 0 by simp [D, Derivation.map_one_eq_zero])
      map_add' := fun a c => TrivSqZeroExt.ext (map_add b a c)
        (show D (a+c) = D a + D c by simp [D, add_mul, Finset.sum_add_distrib])
      map_mul' := fun a c => TrivSqZeroExt.ext (map_mul b a c) (hmul a c) }
  refine ⟨φ, fun _ => rfl, ?_, ?_⟩
  · intro k
    apply TrivSqZeroExt.ext
    · change algebraMap K L (Lie.augmentation A e (Lie.constants A e k)) = algebraMap K L k
      rw [Lie.augmentation_constants]
    · have hd (i : ι) : d i (Lie.constants A e k) = 0 := by
        change d i (algebraMap K (Lie.localRing A e) k) = 0
        simp
      change D (Lie.constants A e k) = 0
      simp [D, hd]
  · intro j
    change D (x j) = z j
    simp [D, dx, ite_mul]

end
end Q484.TangentBase
