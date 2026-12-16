import Q484.HeightGrid.MarkConstant
import Q484.Smooth.GlobalShiftJointField

namespace Q484.Signed
open Q484.HeightGrid Q484.Smooth Q484.Compression Q484.Corners MvPolynomial
open scoped Classical

variable {I J F K X Y W : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut : ℕ}

theorem cm_mark_entry_mul {M D : Matrix X Y K} {d e p q : ℕ} {A B : ℝ}
    (hm : MatrixExpansion c φ R base N factor cut d p A M)
    (hn : MatrixExpansion c φ R base N factor cut e q B D) (hR : ∀ i, 0 ≤ R i) :
    MatrixExpansion c φ R base N factor cut (d+e) (p+q) (A*B)
      (Matrix.of fun i j => M i j * D i j) := by
  obtain ⟨T,P,hp,hP,hg,hd,hi⟩ := hm
  obtain ⟨U,Q,hq,hQ,hg',hd',hi'⟩ := hn
  refine ⟨_,fun i j => (P i j).multiply (Q i j),?_,?_,?_,?_,?_⟩
  · exact fun i j => (MarkSeries.multiply_sum _ _ c φ (hp i j) (hq i j) (hP i j) (hQ i j)).1
  · exact fun i j => (MarkSeries.multiply_sum _ _ c φ (hp i j) (hq i j) (hP i j) (hQ i j)).2
  · exact fun i j => MarkSeries.multiply_gauss _ _ φ R hR (hg i j) (hg' i j)
  · exact fun i j _ hh => MarkSeries.multiply_degree _ _ hh (hd i j) (hd' i j)
  · exact fun i j => (hi i j).multiply (hi' i j)

theorem cm_mark_relabel {M : Matrix X Y K} {d p : ℕ} {B : ℝ}
    (hm : MatrixExpansion c φ R base N factor cut d p B M)
    {Z V : Type} (a : Z → X) (b : V → Y) :
    MatrixExpansion c φ R base N factor cut d p B (M.submatrix a b) := by
  obtain ⟨T,P,hs,hP,hg,hd,hi⟩ := hm
  exact ⟨T,fun i j => P (a i) (b j),fun i j => hs _ _,fun i j => hP _ _,
    fun i j => hg _ _,fun i j => hd _ _,fun i j => hi _ _⟩

variable [Nonempty (MarkParam I J)] [Fintype W]

private theorem cm_mark_indicator (f : X → Y → Prop) [∀ i j, Decidable (f i j)] :
    MatrixExpansion c φ R base N factor cut 0 0 1
      (Matrix.of fun i j => if f i j then (1 : K) else 0) := by
  let M : Matrix X Y F := Matrix.of fun i j => if f i j then 1 else 0
  let σ : F →+* K := φ.comp C
  have he : (Matrix.of fun i j => if f i j then (1 : K) else 0) = M.map σ := by
    ext i j
    by_cases h : f i j <;> simp [M,h]
  rw [he]
  refine MatrixExpansion.constant c φ R σ (fun _ => rfl) M (u := 0) (v := 0)
    (by simp) (by simp) (by simp) ?_ ?_
  · intro i j
    by_cases h : f i j
    · exact ⟨1,by simp [M,h]⟩
    · exact ⟨0,by simp [M,h]⟩
  · intro i j
    by_cases h : f i j <;> simp [M,h]

theorem cm_mark_pi (M : W → Matrix X Y K) (deg jet : W → ℕ) (B : W → ℝ)
    (hM : ∀ a, MatrixExpansion c φ R base N factor cut (deg a) (jet a) (B a) (M a))
    (hR : ∀ i, 0 ≤ R i) :
    MatrixExpansion c φ R base N factor cut (∑ a, deg a) (∑ a, jet a) (∏ a, B a)
      (Matrix.of fun i : W → X => fun j : W → Y => ∏ a, M a (i a) (j a)) := by
  generalize (Finset.univ : Finset W) = s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Finset.prod_empty, ite_true] using
      (cm_mark_indicator (c := c) (φ := φ) (R := R) (base := base) (N := N)
        (factor := factor) (cut := cut) (fun (_ : W → X) (_ : W → Y) => True))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact cm_mark_entry_mul (cm_mark_relabel (hM a) (fun i : W → X => i a) (fun j : W → Y => j a)) ih hR

theorem cm_mark_joint {G : Type} {d J₀ : ℕ} (A : Type) [DecidableEq A]
    (U : W → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (σ : F →+* K) (deg jet : W → ℕ) (B : W → ℝ)
    (hU : ∀ a, MatrixExpansion c φ R base N factor cut (deg a) (jet a) (B a) ((U a).map σ))
    (hR : ∀ i, 0 ≤ R i) (hB : ∀ a, 0 ≤ B a) :
    MatrixExpansion c φ R base N factor cut (∑ a, deg a) (∑ a, jet a) (∏ a, B a)
      ((globalShiftJointField A U).map σ) := by
  let Z := (A × (W → G)) × (W → JetIndex d J₀)
  let ρ := fun (i : Z) (a : W) => (i.2 a, i.1.2 a)
  have hp := cm_mark_relabel (cm_mark_pi (fun a => (U a).map σ) deg jet B hU hR) ρ ρ
  have hi := cm_mark_indicator (c := c) (φ := φ) (R := R) (base := base) (N := N)
    (factor := factor) (cut := cut) (fun i j : Z => i.1.1 = j.1.1)
  have hm := cm_mark_entry_mul hi hp hR
  rw [zero_add, zero_add, one_mul] at hm
  convert hm using 1
  ext i j
  by_cases h : i.1.1 = j.1.1 <;>
    simp [globalShiftJointField_apply, h, ρ, map_prod]

theorem cm_mark_joint_local {G : Type} {d J₀ : ℕ} (A : Type) [DecidableEq A]
    (U : W → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (deg jet : W → ℕ) (B : W → ℝ)
    (hU : ∀ a, MatrixExpansion c φ R base N factor cut (deg a) (jet a) (B a) (U a))
    (hR : ∀ i, 0 ≤ R i) (hB : ∀ a, 0 ≤ B a) :
    MatrixExpansion c φ R base N factor cut (∑ a, deg a) (∑ a, jet a) (∏ a, B a)
      (globalShiftJointField A U) := by
  let Z := (A × (W → G)) × (W → JetIndex d J₀)
  let ρ := fun (i : Z) (a : W) => (i.2 a, i.1.2 a)
  have hp := cm_mark_relabel (cm_mark_pi U deg jet B hU hR) ρ ρ
  have hi := cm_mark_indicator (c := c) (φ := φ) (R := R) (base := base) (N := N)
    (factor := factor) (cut := cut) (fun i j : Z => i.1.1 = j.1.1)
  have hm := cm_mark_entry_mul hi hp hR
  rw [zero_add, zero_add, one_mul] at hm
  convert hm using 1
  ext i j
  by_cases h : i.1.1 = j.1.1 <;>
    simp [globalShiftJointField_apply, h, ρ]

end Q484.Signed


