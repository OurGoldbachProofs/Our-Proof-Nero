import Q473Plus.Surface.WeightedErrorGroup
import Q473Plus.Exact.RealizationLayers
namespace Q473Plus.Exact.Words
open Q473Plus.Surface
open scoped commutatorElement
variable {p n t d : ℕ} [Fact p.Prime] {I G : Type*} [Fintype I] [DecidableEq I]
    [Group G] {w : I → ℤ} {π : G →* (Matrix I I ℤ_[p])ˣ}

def leadingTerm (π : G →* (Matrix I I ℤ_[p])ˣ) (n : ℕ) (w : I → ℤ)
    (t d : ℕ) (g : G) (X : Matrix I I ℤ_[p]) : Prop :=
  g ∈ weightedErrorGroup π n w t ∧ (π g).val - 1 - X ∈ weightedError p n w (t+d)

variable {g h : G} {X Y : Matrix I I ℤ_[p]}

theorem leadingTerm.mul (hd : d ≤ t) (a : leadingTerm π n w t d g X)
    (b : leadingTerm π n w t d h Y) : leadingTerm π n w t d (g*h) (X+Y) := by
  refine ⟨(weightedErrorGroup π n w t).mul_mem a.1 b.1,?_⟩
  have e := weightedError_anti (Nat.add_le_add_left hd t) (weightedError_mul a.1.1 b.1.1)
  rw [map_mul,Units.val_mul]
  convert (weightedError p n w (t+d)).add_mem e
    ((weightedError p n w (t+d)).add_mem a.2 b.2) using 1
  noncomm_ring

theorem leadingTerm.inv (hd : d ≤ t) (a : leadingTerm π n w t d g X) :
    leadingTerm π n w t d g⁻¹ (-X) := by
  refine ⟨(weightedErrorGroup π n w t).inv_mem a.1,?_⟩
  have e := weightedError_anti (Nat.add_le_add_left hd t) (weightedError_mul a.1.1 a.1.2)
  rw [map_inv,sub_mul,mul_sub,Units.mul_inv,mul_one,one_mul] at e
  rw [map_inv]
  convert (weightedError p n w (t+d)).sub_mem
    ((weightedError p n w (t+d)).neg_mem e) a.2 using 1
  abel

theorem leadingTerm.comm (hd : d ≤ t) (a : leadingTerm π n w t d g X)
    (b : leadingTerm π n w t d h Y) :
    leadingTerm π n w (t+t) d ⁅g,h⁆ (X*Y-Y*X) := by
  refine ⟨weightedErrorGroup_comm π n w t t (Subgroup.commutator_mem_commutator a.1 b.1),?_⟩
  let L := weightedError p n w (t+t+d)
  have approx {u v : G} {A B : Matrix I I ℤ_[p]}
      (hu : leadingTerm π n w t d u A) (hv : leadingTerm π n w t d v B) :
      ((π u).val-1)*((π v).val-1)-A*B ∈ L := by
    have ha := (weightedError p n w t).sub_mem hu.1.1
      (weightedError_anti (Nat.le_add_right t d) hu.2)
    rw [sub_sub_cancel] at ha
    have e := weightedError_mul hu.2 hv.1.1
    rw [show t+d+t=t+t+d by omega] at e
    have f := weightedError_mul ha hv.2
    rw [← Nat.add_assoc] at f
    convert L.add_mem e f using 1
    noncomm_ring
  have c := L.sub_mem (approx a b) (approx b a)
  have m := (weightedError p n w (t+t)).sub_mem
    (weightedError_mul a.1.1 b.1.1) (weightedError_mul b.1.1 a.1.1)
  have s := weightedError_anti (Nat.add_le_add_left hd (t+t)) (weightedError_mul m a.1.2)
  have u := weightedError_anti (Nat.add_le_add_left hd (t+t))
    (weightedError_mul (weightedError_mul_right m a.1.2) b.1.2)
  have e := L.add_mem (L.add_mem c s) u
  have eq : ((π g).val-1)*((π h).val-1)-((π h).val-1)*((π g).val-1) =
      (π g).val*(π h).val-(π h).val*(π g).val := by noncomm_ring
  have z : ((π g).val*(π h).val-(π h).val*(π g).val)*(π g⁻¹).val*(π h⁻¹).val =
      (π ⁅g,h⁆).val - 1 := by
    rw [sub_mul,sub_mul,mul_assoc (π h).val,map_inv,map_inv,Units.mul_inv,mul_one,
      Units.mul_inv,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
      Units.val_mul,Units.val_mul,Units.val_mul]
  rw [← z,← eq]
  convert e using 1
  noncomm_ring
end Q473Plus.Exact.Words
