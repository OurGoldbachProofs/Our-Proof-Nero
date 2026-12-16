import Mathlib

namespace Q484.Curve
open TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [CharZero K]
  (L : Type*) [Field L] [Algebra K L] [Algebra F L] [IsScalarTower F K L]

/-- A transcendence basis gives formal smoothness even for arbitrary
extensions of fields in characteristic zero. -/
private theorem smooth_char_zero_field (K L : Type*) [Field K] [CharZero K]
    [Field L] [Algebra K L] : Algebra.FormallySmooth K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L :=
    hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

/-- Give the dual numbers over L their K-structure displaced by D.
Lifting the identity of L through the first projection extends D. -/
theorem extend_field_derivation (D : Derivation F K K) :
    ∃ δ : Derivation F L L, ∀ x : K,
      δ (algebraMap K L x) = algebraMap K L (D x) := by
  let b : K →+* TrivSqZeroExt L L :=
    { toFun := fun x => ⟨algebraMap K L x, algebraMap K L (D x)⟩
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp [D.map_one_eq_zero]
      map_add' := by intro x y; ext <;> simp <;> rfl
      map_mul' := by
        intro x y
        apply TrivSqZeroExt.ext
        · exact map_mul (algebraMap K L) x y
        · change algebraMap K L (D (x*y)) =
            algebraMap K L x * algebraMap K L (D y) +
              algebraMap K L (D x) * algebraMap K L y
          rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,mul_comm (algebraMap K L y)] }
  letI : Algebra K (TrivSqZeroExt L L) := b.toAlgebra
  let p : TrivSqZeroExt L L →ₐ[K] L :=
    { (fstHom F L L).toRingHom with commutes' := fun _ => rfl }
  have hp : Function.Surjective p := fun x => ⟨⟨x,0⟩,rfl⟩
  have hnil : IsNilpotent (RingHom.ker p.toRingHom) := ⟨2,kerIdeal_sq L L⟩
  let _ := smooth_char_zero_field K L
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K L) p hp hnil
  have hs (x : L) : (s x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K L) p hp hnil x
  have hd (x : K) : (s (algebraMap K L x)).snd = algebraMap K L (D x) :=
    congrArg (fun z : TrivSqZeroExt L L => z.snd) (s.commutes x)
  have hm (x y : L) : (s (x*y)).snd = x * (s y).snd + y * (s x).snd := by
    rw [map_mul,snd_mul,hs,hs]
    change x * (s y).snd + (s x).snd * y = _
    rw [mul_comm (s x).snd]
  let d : L →ₗ[F] L :=
    { toFun := fun x => (s x).snd
      map_add' := by intro x y; rw [map_add,snd_add]
      map_smul' := by
        intro c x
        change (s (c • x)).snd = c • (s x).snd
        rw [Algebra.smul_def,Algebra.smul_def,hm,IsScalarTower.algebraMap_apply F K L,
          hd,D.map_algebraMap,map_zero,mul_zero,add_zero] }
  exact ⟨Derivation.mk' d hm,hd⟩

end
end Q484.Curve
