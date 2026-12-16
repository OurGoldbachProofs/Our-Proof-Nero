import Q473Plus.Lie.BracketTensor
namespace Q473Plus.Lie.Grid.Model
open Q473Plus.Effect.Atlas
variable {r : ℕ} {σ R : Type} [CommRing R]
noncomputable def bracket (b : Fin r → Fin r → Fin r → R) :
    (Fin r → R) →ₗ[R] (Fin r → R) →ₗ[R] (Fin r → R) :=
  LinearMap.mk₂ R (fun x y k => ∑ i, ∑ j, b k i j * x i * y j)
    (by intros; ext; simp [mul_add,add_mul,Finset.sum_add_distrib])
    (by
      intros; ext; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl; intros
      apply Finset.sum_congr rfl; intros; ring)
    (by intros; ext; simp [mul_add,Finset.sum_add_distrib])
    (by
      intros; ext; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl; intros
      apply Finset.sum_congr rfl; intros; ring)

noncomputable def functional (f : Fin r → R) : (Fin r → R) →ₗ[R] R where
  toFun x := ∑ i, f i * x i
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring

theorem coordinates (P : (Fin r → R) → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (smul : ∀ (a : R) x, P x → P (a • x))
    (base : ∀ i, P (Pi.single i 1)) (x : Fin r → R) : P x := by
  have e : ∑ i, x i • (Pi.single i 1 : Fin r → R) = x := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← e]
  exact Finset.sum_induction _ P add zero (fun i _ => smul _ _ (base i))

variable (B : (Fin r → R) →ₗ[R] (Fin r → R) →ₗ[R] (Fin r → R))
theorem skew_basis
    (h : ∀ i j, B (Pi.single i 1) (Pi.single j 1) = - B (Pi.single j 1) (Pi.single i 1))
    (x y : Fin r → R) : B x y = - B y x := by
  induction x using coordinates with
  | zero => simp
  | add a b ha hb => simp [ha,hb,add_comm]
  | smul c a ha => simp [ha]
  | base i =>
    induction y using coordinates with
    | zero => simp
    | add a b ha hb => simp [ha,hb,add_comm]
    | smul c a ha => simp [ha]
    | base j => exact h i j

def Jac (x y z : Fin r → R) : Prop := B x (B y z) = B (B x y) z + B y (B x z)

theorem jac_basis
    (h : ∀ i j k, Jac B (Pi.single i 1) (Pi.single j 1) (Pi.single k 1))
    (x y z : Fin r → R) : Jac B x y z := by
  induction x using coordinates with
  | zero => simp [Jac]
  | add a b ha hb => unfold Jac at *; simp only [map_add,LinearMap.add_apply,ha,hb]; abel
  | smul c a ha => unfold Jac at *; simp [ha,smul_add]
  | base i =>
    induction y using coordinates with
    | zero => simp [Jac]
    | add a b ha hb => unfold Jac at *; simp only [map_add,LinearMap.add_apply,ha,hb]; abel
    | smul c a ha => unfold Jac at *; simp [ha,smul_add]
    | base j =>
      induction z using coordinates with
      | zero => simp [Jac]
      | add a b ha hb => unfold Jac at *; simp only [map_add,LinearMap.add_apply,ha,hb]; abel
      | smul c a ha => unfold Jac at *; simp [ha,smul_add]
      | base k => exact h i j k
end Q473Plus.Lie.Grid.Model
