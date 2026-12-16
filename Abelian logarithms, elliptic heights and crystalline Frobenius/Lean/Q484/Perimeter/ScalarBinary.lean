


import Q484.Perimeter.Scalar
import Q484.Spectral.HalfPerimeter

namespace Q484.Perimeter.Scalar
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
open Q484.Spectral (cartesianLength)
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S]

theorem binary_value (G : OrdinarySystem 𝕜 S) (A B : S → Type)
    [fA : ∀ i, Fintype (A i)] [fB : ∀ i, Fintype (B i)]
    (T : (∀ i, A i) → 𝕜) (U : (∀ i, B i) → 𝕜) :
    G.value (fun i => A i × B i)
      (fun y => T (fun i => (y i).1) * U (fun i => (y i).2)) =
      G.value A T * G.value B U := by
  let d : Bool → S → Type := fun b => cond b A B
  let inst : ∀ b i, Fintype (d b i) :=
    Bool.rec (motive := fun b => ∀ i, Fintype (d b i))
      fB fA
  let V : ∀ b, (∀ i, d b i) → 𝕜 :=
    Bool.rec (motive := fun b => (∀ i, d b i) → 𝕜) U T
  let e : ∀ i, A i × B i ≃ (∀ b, d b i) := fun i =>
    { toFun := fun y => Bool.rec (motive := fun b => d b i) y.2 y.1
      invFun := fun y => (y true, y false)
      left_inv := fun _ => rfl
      right_inv := fun _ => by funext b; cases b <;> rfl }
  have hv := (G.relabel (D := fun i => A i × B i) (E := fun i => ∀ b, d b i)
    e (siteProduct V)).trans (G.mult Bool d V)
  simp only [siteProduct, Fintype.prod_bool] at hv
  exact hv

theorem binary_diagonal_le (G : OrdinarySystem 𝕜 S) {I J K L : Set S}
    {D E F H : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype H]
    (hK : K.Nonempty) (hL : L.Nonempty)
    (M : ∀ i : S, ((i ∈ I → D) × (i ∈ J → E)) → ((i ∈ K → F) × (i ∈ L → H)) → 𝕜)
    (eq : ∀ x : ∀ i : S, ((i ∈ I → D) × (i ∈ J → E)),
      fullDiagonal I D (fun i => (x i).1) * fullDiagonal J E (fun i => (x i).2) =
      ∑ f : F, ∑ h : H, ∏ i, M i (x i) ((fun _ => f), (fun _ => h))) :
    G.value (fun i => i ∈ I → D) (fullDiagonal I D) *
      G.value (fun i => i ∈ J → E) (fullDiagonal J E) ≤
    G.value (fun i => i ∈ K → F) (fullDiagonal K F) *
      G.value (fun i => i ∈ L → H) (fullDiagonal L H) := by
  let A := fun i : S => (i ∈ I → D) × (i ∈ J → E)
  let B := fun i : S => (i ∈ K → F) × (i ∈ L → H)
  let r : F × H → ∀ i, B i := fun z _ => (fun _ => z.1, fun _ => z.2)
  have inj : Function.Injective r := by
    obtain ⟨a,ha⟩ := hK
    obtain ⟨b,hb⟩ := hL
    intro u v h
    exact Prod.ext (congrArg (fun y : ∀ i, B i => (y a).1 ha) h)
      (congrArg (fun y : ∀ i, B i => (y b).2 hb) h)
  let T : (∀ i, B i) → 𝕜 := fun y =>
    fullDiagonal K F (fun i => (y i).1) * fullDiagonal L H (fun i => (y i).2)
  have tr (z : F × H) : T (r z) = 1 := by
    unfold T fullDiagonal
    rw [if_pos ⟨z.1, fun _ _ => rfl⟩, if_pos ⟨z.2, fun _ _ => rfl⟩, one_mul]
  have eqT : (fun x : ∀ i, A i =>
      fullDiagonal I D (fun i => (x i).1) * fullDiagonal J E (fun i => (x i).2)) =
      contractSites M T := by
    funext x
    rw [eq x]
    unfold contractSites
    let C := Finset.univ.image r
    have sub : C ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset sub, Finset.sum_image inj.injOn, Fintype.sum_prod_type]
    · simp only [tr, mul_one]
      rfl
    · intro y _ hy
      by_cases hk : ∃ a : F, ∀ i (h : i ∈ K), (y i).1 h = a
      · by_cases hl : ∃ b : H, ∀ i (h : i ∈ L), (y i).2 h = b
        · obtain ⟨a,ha⟩ := hk
          obtain ⟨b,hb⟩ := hl
          exfalso
          apply hy
          exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_univ _, funext fun i =>
            Prod.ext (funext fun h => (ha i h).symm) (funext fun h => (hb i h).symm)⟩
        · simp only [T, fullDiagonal, if_neg hl, mul_zero]
      · simp only [T, fullDiagonal, if_neg hk, zero_mul, mul_zero]
  rw [← binary_value, ← binary_value, eqT]
  exact G.mono A B M T

end
end Q484.Perimeter.Scalar


