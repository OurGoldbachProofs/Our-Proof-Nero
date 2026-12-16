import Q484.Compression.MultiDegree

namespace Q484.Compression

variable {σ : Type*}

/-- Ambient monomials before applying the proper-degree projection. -/
structure ExponentBox (full : Finset σ) (m J : ℕ) where
  val : σ →₀ ℕ
  full_lt : ∀ x ∈ full, val x < m
  degree_lt : val.degree < J

namespace ExponentBox

variable {full : Finset σ} {m J : ℕ}

@[ext] theorem ext {a b : ExponentBox full m J} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

instance [DecidableEq σ] : DecidableEq (ExponentBox full m J) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨ext, congrArg val⟩

def inclusion (full : Finset σ) (m J : ℕ) : ExponentBox full m J ↪ (σ →₀ ℕ) :=
  ⟨val, fun _ _ => ext⟩

@[simp] theorem inclusion_apply (e : ExponentBox full m J) :
    inclusion full m J e = e.val := rfl

theorem exists_iff (e : σ →₀ ℕ) :
    (∃ a : ExponentBox full m J, a.val = e) ↔
      (∀ x ∈ full, e x < m) ∧ e.degree < J := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.full_lt, a.degree_lt⟩
  · rintro ⟨h,k⟩
    exact ⟨⟨e,h,k⟩,rfl⟩

theorem range_inclusion (full : Finset σ) (m J : ℕ) :
    Set.range (inclusion full m J) =
      {e : σ →₀ ℕ | (∀ x ∈ full, e x < m) ∧ e.degree < J} :=
  Set.ext fun e => exists_iff e

theorem coord_lt (e : ExponentBox full m J) (x : σ) : e.val x < J := by
  classical
  apply lt_of_le_of_lt _ e.degree_lt
  change e.val x ≤ ∑ i ∈ e.val.support, e.val i
  by_cases h : x ∈ e.val.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.mp h]
    exact Nat.zero_le _

noncomputable instance [Fintype σ] : Fintype (ExponentBox full m J) := by
  classical
  refine Fintype.ofInjective (fun e : ExponentBox full m J =>
    fun x : σ => (⟨e.val x, e.coord_lt x⟩ : Fin J)) ?_
  intro a b h
  apply ext
  exact Finsupp.ext fun x => congrArg Fin.val (congrFun h x)

theorem full_bound (e : ExponentBox full m J) :
    blockDegree full e.val ≤ full.card * (m-1) := by
  calc
    _ ≤ ∑ _x ∈ full, (m-1) := by
      apply Finset.sum_le_sum
      intro x hx
      have := e.full_lt x hx
      omega
    _ = _ := by simp

variable [Fintype σ] [DecidableEq σ]

theorem split_degree (e : ExponentBox full m J) :
    blockDegree fullᶜ e.val + blockDegree full e.val = e.val.degree :=
  blockDegree_split full e.val

theorem proper_lt (e : ExponentBox full m J) : blockDegree fullᶜ e.val < J := by
  have := e.split_degree
  have := e.degree_lt
  omega

noncomputable def fullPart (e : ExponentBox full m J) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => if x ∈ full then e.val x else 0

noncomputable def properPart (e : ExponentBox full m J) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => if x ∈ full then 0 else e.val x

@[simp] theorem fullPart_apply (e : ExponentBox full m J) (x : σ) :
    e.fullPart x = if x ∈ full then e.val x else 0 := rfl

@[simp] theorem properPart_apply (e : ExponentBox full m J) (x : σ) :
    e.properPart x = if x ∈ full then 0 else e.val x := rfl

theorem parts_add (e : ExponentBox full m J) : e.fullPart + e.properPart = e.val := by
  ext x
  by_cases h : x ∈ full <;> simp [h]

theorem fullPart_degree (e : ExponentBox full m J) :
    e.fullPart.degree = blockDegree full e.val := by
  rw [← blockDegree_split full]
  have h : blockDegree fullᶜ e.fullPart = 0 := by
    exact Finset.sum_eq_zero fun x hx => by simp [Finset.mem_compl.mp hx]
  rw [h, zero_add]
  exact Finset.sum_congr rfl fun x hx => by simp [hx]

theorem properPart_degree (e : ExponentBox full m J) :
    e.properPart.degree = blockDegree fullᶜ e.val := by
  rw [← blockDegree_split full]
  have h : blockDegree full e.properPart = 0 := by
    exact Finset.sum_eq_zero fun x hx => by simp [hx]
  rw [h, add_zero]
  exact Finset.sum_congr rfl fun x hx => by simp [Finset.mem_compl.mp hx]

end ExponentBox
end Q484.Compression
