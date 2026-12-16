import Q484.Curve.StackedRowsSplit
import Q484.Curve.SplitThreshold

namespace Q484.Curve
open Module
open scoped Classical
set_option maxHeartbeats 1400000

variable {ι F L E G : Type*} [Fintype ι] [Field F] [Field L] [Algebra F L]
    [AddCommGroup E] [Module L E] (m n a : ι → ℕ) (B : ι → Type*) [∀ j, Fintype (B j)]

theorem stackedSpanRank (R : E ≃ₗ[L] (∀ j, B j → Fin (a j) → L))
    (stack : ∀ j, Matrix (Fin (m j * n j)) (Fin (a j)) L) (log : G → E)
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (m j * n j) × Fin (a j) =>
      stack s.1 s.2.1 s.2.2))
    (membership : ∀ y, y ∈ Submodule.span L (Set.range log) ↔ ∀ j b,
      R y j b ∈ Submodule.span L (Set.range fun k : Fin (min (m j*n j) (a j)) =>
        stack j (Fin.castLE (min_le_left _ _) k))) :
    finrank L (Submodule.span L (Set.range log)) =
      ∑ j, Fintype.card (B j) * min (m j*n j) (a j) := by
  let M (j : ι) := (stack j).submatrix (Fin.castLE (min_le_left _ (a j))) id
  let S (j : ι) := Submodule.span L (Set.range fun k => M j k)
  have rank (j : ι) : finrank L (S j) = min (m j*n j) (a j) :=
    stackedRowDimension a (fun i => min (m i*n i) (a i))
      (fun i => splitThresholdReindex (m i*n i) (a i)) M
      (stackedGenericMin m n a stack generic) j
  let q : Submodule.span L (Set.range log) →ₗ[L] (∀ j, B j → S j) := {
    toFun y j b := ⟨R y.val j b,(membership y.val).mp y.property j b⟩
    map_add' := by
      intro x y
      funext j b
      apply Subtype.ext
      exact congrFun (congrFun (map_add R x.val y.val) j) b
    map_smul' := by
      intro r x
      funext j b
      apply Subtype.ext
      exact congrFun (congrFun (map_smul R r x.val) j) b }
  have inj : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    apply R.injective
    funext j b
    exact congrArg Subtype.val (congrFun (congrFun h j) b)
  have surj : Function.Surjective q := by
    intro z
    obtain ⟨y,hy⟩ := R.surjective (fun j b => (z j b).val)
    have h : y ∈ Submodule.span L (Set.range log) := by
      apply (membership y).mpr
      intro j b
      rw [hy]
      exact (z j b).property
    refine ⟨⟨y,h⟩,?_⟩
    funext j b
    exact Subtype.ext (congrFun (congrFun hy j) b)
  rw [(LinearEquiv.ofBijective q ⟨inj,surj⟩).finrank_eq,Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro j _
  rw [Module.finrank_pi_fintype]
  simp [rank]

variable (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (sep : ∀ x y, (∀ j b, R j b x = R j b y) → x = y)
    (dim : ∑ j, Fintype.card (B j) * a j = finrank L E)
    (sur : ∀ v : ∀ j, B j → Fin (a j) → L, ∃ x, ∀ j b, R j b x = v j b)
    (stack : ∀ j, Matrix (Fin (m j * n j)) (Fin (a j)) L) (log : G → E)
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (m j * n j) × Fin (a j) =>
      stack s.1 s.2.1 s.2.2))
    (membership : ∀ y, y ∈ Submodule.span L (Set.range log) ↔ ∀ j b,
      R j b y ∈ Submodule.span L (Set.range fun k : Fin (min (m j*n j) (a j)) =>
        stack j (Fin.castLE (min_le_left _ _) k)))

include sep dim in
theorem stackedRowsEquivOfDim :
    Function.Bijective (fun y => fun j b => R j b y) := by
  let q : E →ₗ[L] (∀ j, B j → Fin (a j) → L) :=
    LinearMap.pi fun j => LinearMap.pi (R j)
  have hi : Function.Injective q := fun x y h => sep x y fun j b => congrFun (congrFun h j) b
  letI : FiniteDimensional L E := Module.Finite.of_injective q hi
  have hd : finrank L E = finrank L (∀ j, B j → Fin (a j) → L) := by
    rw [← dim,Module.finrank_pi_fintype]
    apply Finset.sum_congr rfl
    intro j _
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := q) hd).mp hi⟩

include sep sur generic membership in
theorem stackedSpanRank_of_rows :
    finrank L (Submodule.span L (Set.range log)) =
      ∑ j, Fintype.card (B j) * min (m j*n j) (a j) := by
  let q : E →ₗ[L] (∀ j, B j → Fin (a j) → L) :=
    LinearMap.pi fun j => LinearMap.pi (R j)
  have hi : Function.Injective q := fun x y h => sep x y fun j b => congrFun (congrFun h j) b
  have hs : Function.Surjective q := by
    intro v
    obtain ⟨x,hx⟩ := sur v
    exact ⟨x,funext fun j => funext (hx j)⟩
  exact stackedSpanRank m n a B (LinearEquiv.ofBijective q ⟨hi,hs⟩) stack log generic membership

include sep dim generic membership in
theorem stackedSpanRank_of_dim :
    finrank L (Submodule.span L (Set.range log)) =
      ∑ j, Fintype.card (B j) * min (m j*n j) (a j) := by
  refine stackedSpanRank_of_rows m n a B R sep ?_ stack log generic membership
  intro v
  obtain ⟨x,hx⟩ := (stackedRowsEquivOfDim a B R sep dim).surjective v
  exact ⟨x,fun j b => congrFun (congrFun hx j) b⟩

theorem stackedSpanDimension {I : Type*} [Fintype I] {g : ℕ}
    (n d e : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)]
    (a : (Σ i, σ i) → ℕ) (hd : ∀ i, d i = ∑ s, n i * a ⟨i,s⟩)
    (hg : g = ∑ i, e i * d i) (trans : (Fin g → L) ≃ₗ[L] E) :
    (∑ j : Σ i, σ i, Fintype.card (Fin (e j.1) × Fin (n j.1)) * a j) = finrank L E := by
  rw [← trans.finrank_eq,Module.finrank_pi,Fintype.card_fin,hg,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd,Finset.mul_sum]
  simp [mul_assoc]

end Q484.Curve
