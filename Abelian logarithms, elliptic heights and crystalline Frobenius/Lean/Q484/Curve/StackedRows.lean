import Q484.Curve.StackedGraph
namespace Q484.Curve
open Module
variable {ι L E G : Type*} [Field L] [AddCommGroup E] [Module L E]

theorem stackedRowsFull (a w : ι → ℕ) (B : ι → Type*)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (sep : ∀ x y, (∀ j b, R j b x = R j b y) → x = y)
    (stack : ∀ j, Matrix (Fin (w j)) (Fin (a j)) L)
    (log : G → E) (coeff : G → ∀ j, B j → Fin (w j) → L)
    (split : Submodule.span L (Set.range coeff) = ⊤)
    (action : ∀ x j b, R j b (log x) =
      Fintype.linearCombination L (fun k => stack j k) (coeff x j b)) (y : E) :
    y ∈ Submodule.span L (Set.range log) ↔ ∀ j b,
      R j b y ∈ Submodule.span L (Set.range fun k => stack j k) := by
  classical
  let P (j : ι) := Fintype.linearCombination L (fun k => stack j k)
  constructor
  · intro hy j b
    rw [← Fintype.range_linearCombination L (fun k => stack j k)]
    apply (show Submodule.span L (Set.range log) ≤ (P j).range.comap (R j b) from ?_) hy
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨coeff x j b,(action x j b).symm⟩
  intro h
  have ex (j : ι) (b : B j) : ∃ c, P j c = R j b y := by
    have h' := h j b
    rw [← Fintype.range_linearCombination L (fun k => stack j k)] at h'
    exact h'
  choose c hc using ex
  have cy : c ∈ Submodule.span L (Set.range coeff) := by rw [split]; trivial
  have lift (v : ∀ j, B j → Fin (w j) → L) (hv : v ∈ Submodule.span L (Set.range coeff)) :
      ∃ z ∈ Submodule.span L (Set.range log), ∀ j b, P j (v j b) = R j b z := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x,rfl⟩ := hv
      exact ⟨log x,Submodule.subset_span ⟨x,rfl⟩,fun j b => (action x j b).symm⟩
    | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
    | add v u _ _ hv hu =>
      obtain ⟨x,hx,ex⟩ := hv
      obtain ⟨z,hz,ez⟩ := hu
      exact ⟨x+z,Submodule.add_mem _ hx hz,by intros; simp [ex,ez]⟩
    | smul r v _ hv =>
      obtain ⟨x,hx,ex⟩ := hv
      exact ⟨r • x,Submodule.smul_mem _ r hx,by intros; simp [ex]⟩
  obtain ⟨z,hz,he⟩ := lift c cy
  rwa [sep y z (fun j b => (hc j b).symm.trans (he j b))]

theorem stackedRows [Finite ι] {F : Type*} [Field F] [Algebra F L]
    (a w : ι → ℕ) (B : ι → Type*)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (sep : ∀ x y, (∀ j b, R j b x = R j b y) → x = y)
    (stack : ∀ j, Matrix (Fin (w j)) (Fin (a j)) L)
    (log : G → E) (coeff : G → ∀ j, B j → Fin (w j) → L)
    (split : Submodule.span L (Set.range coeff) = ⊤)
    (action : ∀ x j b, R j b (log x) =
      Fintype.linearCombination L (fun k => stack j k) (coeff x j b))
    (r : ι → ℕ) (hr : ∀ j, r j = min (w j) (a j))
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (agree : ∀ j k, M j k = stack j (Fin.castLE ((hr j).trans_le (min_le_left _ _)) k))
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2)) (y : E) :
    y ∈ Submodule.span L (Set.range log) ↔ ∀ j b,
      R j b y ∈ Submodule.span L (Set.range fun k => M j k) := by
  have he (j : ι) : Submodule.span L (Set.range fun k => M j k) =
      Submodule.span L (Set.range fun k => stack j k) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_mono
      rintro _ ⟨k,rfl⟩
      exact ⟨_,(agree j k).symm⟩
    rw [stackedRowDimension a r e M generic j,hr]
    apply le_min
    · rw [← Fintype.range_linearCombination L (fun k => stack j k)]
      simpa using LinearMap.finrank_range_le (Fintype.linearCombination L (fun k => stack j k))
    · simpa using Submodule.finrank_le (Submodule.span L (Set.range fun k => stack j k))
  simp_rw [he]
  exact stackedRowsFull a w B R sep stack log coeff split action y

end Q484.Curve
