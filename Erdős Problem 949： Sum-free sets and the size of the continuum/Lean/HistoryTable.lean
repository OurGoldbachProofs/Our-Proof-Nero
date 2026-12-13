import HistoryRelabel

namespace E949.Restriction.Padding

open E949.Ranked
open scoped Classical
variable {α : Type} [LinearOrder α] [OrderBot α] {n : ℕ} {X Y : Frame α}

abbrev Table (n : ℕ) :=
  (Fin n → Fin n → Bool) × (Fin n → Finset (Fin n) → Bool) ×
  (Fin n → Fin n → Fin n → Bool)

instance tableFinite (n : ℕ) : Finite (Table n) := by
  unfold Table
  infer_instance

noncomputable def table (X : Frame α) (a : Fin n ≃ X.coord) : Table n :=
  (fun i j => decide (X.ht (a i) ≤ X.ht (a j)),
   fun i D => decide (rank X.ht X.pair (D.image a) < X.ht (a i)),
   fun i j k => decide (a k ∈ X.closure (a i) (a j)))

theorem reflect_decide {p q : Prop} [Decidable p] [Decidable q]
    (eq : decide p = decide q) : p ↔ q := by
  exact Iff.of_eq (propext (by
    constructor
    · intro hp
      exact of_decide_eq_true (eq.symm.trans (decide_eq_true hp))
    · intro hq
      exact of_decide_eq_true (eq.trans (decide_eq_true hq))))

theorem branch_of_table (a : Fin n ≃ X.coord) (b : Fin n ≃ Y.coord)
    (eq : table X a = table Y b) :
    Branch X Y Set.univ (a.symm.trans b) := by
  constructor
  · intro i _ j _
    have h := congrArg (fun t : Table n => t.1 (a.symm i) (a.symm j)) eq
    simp only [table,Equiv.apply_symm_apply] at h
    exact reflect_decide h
  · intro i _ D _
    have h := congrArg (fun t : Table n => t.2.1 (a.symm i) (D.image a.symm)) eq
    have inv : (D.image a.symm).image a = D := by
      ext j
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩
        rwa [Equiv.apply_symm_apply]
      · intro hj
        exact ⟨a.symm j,⟨j,hj,rfl⟩,a.apply_symm_apply j⟩
    simp only [table,Equiv.apply_symm_apply,inv] at h
    rw [Finset.image_image] at h
    exact reflect_decide h
  · intro i _ j _ _ k _
    have h := congrArg (fun t : Table n => t.2.2 (a.symm i) (a.symm j) (a.symm k)) eq
    simp only [table,Equiv.apply_symm_apply] at h
    exact reflect_decide h

theorem extension_of_table (a : Fin n ≃ X.coord) (b : Fin n ≃ Y.coord)
    (eq : table X a = table Y b)
    (spec : pull a '' X.spectrum = pull b '' Y.spectrum) :
    Extension (⟨X,Set.univ⟩ : State α) (⟨Y,Set.univ⟩ : State α)
      (a.symm.trans b) (pull (a.symm.trans b).symm) := by
  refine ⟨rfl,(a.symm.trans b).injective,?_,branch_of_table a b eq,?_,?_⟩
  · constructor
    · intro v j
      exact congrArg v ((a.symm.trans b).symm_apply_apply j)
    · intro _ i outside
      exact False.elim (outside ((a.symm.trans b).surjective i))
  · change Set.univ = (a.symm.trans b) '' Set.univ
    rw [Set.image_univ,Set.range_eq_univ.mpr (a.symm.trans b).surjective]
  · change Y.spectrum = pull (a.symm.trans b).symm '' X.spectrum
    ext y
    constructor
    · intro hy
      have h : pull b y ∈ pull a '' X.spectrum := by
        rw [spec]
        exact ⟨y,hy,rfl⟩
      obtain ⟨x,hx,he⟩ := h
      refine ⟨x,hx,?_⟩
      funext i
      have v := congrFun he (b.symm i)
      change x (a (b.symm i)) = y i
      simpa only [pull,Equiv.apply_symm_apply] using v
    · rintro ⟨x,hx,rfl⟩
      have h : pull a x ∈ pull b '' Y.spectrum := by
        rw [← spec]
        exact ⟨x,hx,rfl⟩
      obtain ⟨y,hy,he⟩ := h
      have same : pull (a.symm.trans b).symm x = y := by
        funext i
        have v := congrFun he.symm (b.symm i)
        change x (a (b.symm i)) = y i
        simpa only [pull,Equiv.apply_symm_apply] using v
      rwa [same]

#print axioms extension_of_table
end E949.Restriction.Padding


