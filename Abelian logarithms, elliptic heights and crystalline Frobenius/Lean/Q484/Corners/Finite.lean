import Q484.Compression.Corner
import Q484.Compression.LocalRank

noncomputable section
namespace Q484.Corners
open Finset Q484.Compression
open scoped Classical

variable {ι I : Type*} [DecidableEq ι] {N : ℕ} [NeZero N]
  (S : Finset (Finset ι)) (ρ Δ : ι → ZMod N)

def finiteDownMatrix : Matrix ↥S ↥S (ZMod N) :=
  Matrix.of fun q c => cornerWeight ρ q.val c.val

theorem finiteDown_mul_neg
    (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S) :
    finiteDownMatrix S ρ * finiteDownMatrix S (-ρ) = 1 := by
  ext q c
  rw [Matrix.mul_apply]
  let f := fun t => cornerWeight ρ q.val t * cornerWeight (-ρ) t c.val
  calc
    _ = ∑ t ∈ S, f t := by
      refine sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · exact fun t _ => t.property
      · exact fun _ _ _ _ h => Subtype.ext h
      · exact fun t ht => ⟨⟨t, ht⟩, mem_univ _, rfl⟩
      · exact fun _ _ => rfl
    _ = ∑ t ∈ c.val.powerset, f t := by
      symm
      have hsub : c.val.powerset ⊆ S := fun t ht =>
        hS c.val c.property t (mem_powerset.mp ht)
      refine sum_subset hsub ?_
      intro t _ ht
      have hn : ¬ t ⊆ c.val := mt mem_powerset.mpr ht
      simp [f, cornerWeight, hn]
    _ = cornerWeight (ρ + -ρ) q.val c.val :=
      corner_convolution c.val ρ (-ρ) q.val c.val (Subset.refl _)
    _ = _ := by
      rw [add_neg_cancel, Matrix.one_apply]
      by_cases h : q = c
      · subst c
        simp [cornerWeight]
      rw [if_neg h]
      by_cases hqc : q.val ⊆ c.val
      · have hn : (c.val \ q.val).Nonempty := by
          by_contra he
          exact h (Subtype.ext (Subset.antisymm hqc
            (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he))))
        obtain ⟨i, hi⟩ := hn
        rw [cornerWeight, if_pos hqc, Finset.prod_eq_zero hi (by simp)]
      · simp [cornerWeight, hqc]

theorem finiteDown_neg_mul
    (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S) :
    finiteDownMatrix S (-ρ) * finiteDownMatrix S ρ = 1 := by
  simpa only [neg_neg] using finiteDown_mul_neg S (-ρ) hS

theorem finiteDown_column (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S) (c : ↥S) :
    (∏ i ∈ c.val, (ρ i + Δ i)) =
      ∑ q : ↥S, (∏ i ∈ q.val, Δ i) * finiteDownMatrix S ρ q c := by
  let f := fun q : Finset ι => (∏ i ∈ q, Δ i) * cornerWeight ρ q c.val
  symm
  calc
    _ = ∑ q ∈ S, f q := by
      refine sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · exact fun t _ => t.property
      · exact fun _ _ _ _ h => Subtype.ext h
      · exact fun t ht => ⟨⟨t, ht⟩, mem_univ _, rfl⟩
      · exact fun _ _ => rfl
    _ = ∑ q ∈ c.val.powerset, f q := by
      symm
      have hsub : c.val.powerset ⊆ S := fun q hq =>
        hS c.val c.property q (mem_powerset.mp hq)
      refine sum_subset hsub ?_
      intro t _ ht
      have hn : ¬ t ⊆ c.val := mt mem_powerset.mpr ht
      simp [f, cornerWeight, hn]
    _ = _ := by
      simp only [add_comm (ρ _) (Δ _), Finset.prod_add]
      exact sum_congr rfl fun q hq => by simp [f, cornerWeight, mem_powerset.mp hq]

theorem finiteDown_eval (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S) (η : ↥S → ZMod N) :
    (∑ c : ↥S, (∏ i ∈ c.val, (ρ i + Δ i)) * η c) =
      ∑ q : ↥S, (∏ i ∈ q.val, Δ i) * (finiteDownMatrix S ρ).mulVec η q := by
  simp only [finiteDown_column S ρ Δ hS, Finset.sum_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]



/-- The allowed labels can satisfy joint restrictions on the maximal coordinates. -/
def maximalCondition (P : (↥S → ZMod N) → Prop) : Prop :=
  ∀ x y, P x → (∀ q : ↥S, (∀ c : ↥S, q.val ⊆ c.val → c = q) → y q = x q) → P y

variable (P : (↥S → ZMod N) → Prop) (hP : maximalCondition S P)

def finiteMap (hp : maximalCondition S P) (x : Subtype P) : Subtype P :=
  ⟨(finiteDownMatrix S ρ).mulVec x.val, by
    refine hp x.val _ x.property ?_
    intro q hq
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_eq_single_of_mem q (mem_univ _)]
    · simp [finiteDownMatrix, cornerWeight]
    · intro c _ hc
      have hn : ¬ q.val ⊆ c.val := mt (hq c) hc
      simp only [finiteDownMatrix, Matrix.of_apply, cornerWeight, if_neg hn, zero_mul]⟩

def finitePerm (hp : maximalCondition S P) (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S) :
    Equiv.Perm (Subtype P) where
  toFun := finiteMap S ρ P hp
  invFun := finiteMap S (-ρ) P hp
  left_inv x := by
    apply Subtype.ext
    change (finiteDownMatrix S (-ρ)).mulVec ((finiteDownMatrix S ρ).mulVec x.val) = x.val
    rw [Matrix.mulVec_mulVec, finiteDown_neg_mul S ρ hS, Matrix.one_mulVec]
  right_inv x := by
    apply Subtype.ext
    change (finiteDownMatrix S ρ).mulVec ((finiteDownMatrix S (-ρ)).mulVec x.val) = x.val
    rw [Matrix.mulVec_mulVec, finiteDown_mul_neg S ρ hS, Matrix.one_mulVec]

variable {X : Type*} [Fintype X] [DecidableEq X]

def finitePull (e : Equiv.Perm X) : Matrix X X ℂ :=
  Matrix.of fun x y => if e x = y then 1 else 0

theorem finitePull_inv (e : Equiv.Perm X) :
    finitePull e * finitePull e.symm = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (e x) (Finset.mem_univ _)]
  · simp [finitePull, Matrix.one_apply]
  · intro z _ hz
    simp [finitePull, Ne.symm hz]

theorem finitePull_diag (e : Equiv.Perm X) (f g : X → ℂ) (h : ∀ x, f x = g (e x)) :
    Matrix.diagonal f = finitePull e * Matrix.diagonal g * finitePull e.symm := by
  have he : finitePull e * Matrix.diagonal g = Matrix.diagonal f * finitePull e := by
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hy : e x = y
    · subst y
      simp [finitePull, h]
    · simp [finitePull, hy]
  rw [he, Matrix.mul_assoc, finitePull_inv, Matrix.mul_one]

variable [Fintype I] [DecidableEq I]

def finiteLetter (χ : I → ZMod N → ℂ) (r : I → ι → ZMod N) :
    Matrix (Subtype P × I) (Subtype P × I) ℂ :=
  Matrix.blockDiagonal fun i => Matrix.diagonal fun x : Subtype P =>
    χ i (∑ c : ↥S, (∏ j ∈ c.val, r i j) * x.val c)

/-- Lines 640–660. One inverse pair for every localized shift and every finite letter. -/
theorem finite_local_phase (hp : maximalCondition S P) (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S)
    (r : I → ι → ZMod N) :
    ∃ C D : Matrix (Subtype P × I) (Subtype P × I) ℂ,
      C * D = 1 ∧ D * C = 1 ∧
      (∀ Z : Matrix I I ℂ, (∀ i j, Z i j ≠ 0 → r i = r j) →
        D * registerShift (Subtype P) Z * C = registerShift (Subtype P) Z) ∧
      ∀ (χ : I → ZMod N → ℂ) (δ : I → ι → ZMod N),
        finiteLetter S P χ (r + δ) = C * finiteLetter S P χ δ * D := by
  let e := fun i => finitePerm S (r i) P hp hS
  let C := fun i => finitePull (e i)
  let D := fun i => finitePull (e i).symm
  have hcd (i : I) : C i * D i = 1 := finitePull_inv (e i)
  have hdc (i : I) : D i * C i = 1 := finitePull_inv (e i).symm
  refine ⟨Matrix.blockDiagonal C, Matrix.blockDiagonal D, local_inverse C D hcd,
    local_inverse D C hdc, ?_, ?_⟩
  · intro Z hz
    apply local_conjugation D C Z _ hdc
    intro i j hij
    exact congrArg (fun t => finitePull (finitePerm S t P hp hS).symm) (hz i j hij)
  · intro χ δ
    unfold finiteLetter
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    apply congrArg Matrix.blockDiagonal
    funext i
    apply finitePull_diag (e i)
    intro x
    exact congrArg (χ i) (finiteDown_eval S (r i) (δ i) hS x.val)

end Q484.Corners
