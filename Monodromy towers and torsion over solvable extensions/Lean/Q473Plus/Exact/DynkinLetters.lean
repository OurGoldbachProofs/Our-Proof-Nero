import Q473Plus.Exact.DynkinEvaluate

namespace Q473Plus.Exact
open Q473Plus.Lie

inductive DynkinLetter
  | first | second | negFirst | negSecond

def DynkinLetter.eval {A : Type*} [Neg A] (x y : A) : DynkinLetter → A
  | .first => x
  | .second => y
  | .negFirst => -x
  | .negSecond => -y

structure DynkinTerm (n : ℕ) where
  u : DynkinLetter
  v : DynkinLetter
  zs : List DynkinLetter
  blocks : List ℕ
  k : ℕ
  weight : blocks.sum = n
  length : zs.length + 2 = n
  positive : 0 < k
  bound : k ≤ n
  degree : 3 ≤ n

namespace DynkinTerm
variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module ℚ_[p] A] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    {n : ℕ}

def denominator (t : DynkinTerm n) : ℕ := n * t.k * (t.blocks.map Nat.factorial).prod

theorem denominator_pos (t : DynkinTerm n) : 0 < t.denominator := by
  have hp (m : List ℕ) : 0 < (m.map Nat.factorial).prod := by
    induction m with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (Nat.factorial_pos a) ih
  exact Nat.mul_pos (Nat.mul_pos (by have := t.degree; omega) t.positive) (hp _)

noncomputable def value (t : DynkinTerm n) (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (x y : A) : A :=
  (t.denominator : ℚ_[p])⁻¹ • nested B (t.u.eval x y) (t.v.eval x y)
    (t.zs.map (DynkinLetter.eval x y))

theorem value_spec (t : DynkinTerm n) (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (x y : A) :
    let L := Submodule.span ℤ_[p] ({x,y} : Set A)
    ∃ u ∈ L, ∃ v ∈ L, ∃ zs : List A, (∀ z ∈ zs, z ∈ L) ∧
      ∃ (m : List ℕ) (k d : ℕ), m.sum = n ∧ zs.length + 2 = n ∧ 0 < k ∧
        k ≤ n ∧ 3 ≤ n ∧ d = n*k*(m.map Nat.factorial).prod ∧
        (d : ℤ_[p]) • t.value B x y = nested B u v zs := by
  intro L
  have hx : x ∈ L := Submodule.subset_span (by simp)
  have hy : y ∈ L := Submodule.subset_span (by simp)
  have mem (a : DynkinLetter) : a.eval x y ∈ L := by
    cases a
    · exact hx
    · exact hy
    · exact L.neg_mem hx
    · exact L.neg_mem hy
  refine ⟨_,mem t.u,_,mem t.v,t.zs.map (DynkinLetter.eval x y),?_,t.blocks,t.k,
    t.denominator,t.weight,by rw [List.length_map,t.length],t.positive,t.bound,t.degree,rfl,?_⟩
  · intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact mem a
  · have ne : (t.denominator : ℚ_[p]) ≠ 0 := by exact_mod_cast t.denominator_pos.ne'
    rw [← IsScalarTower.algebraMap_smul ℚ_[p] (t.denominator : ℤ_[p]),map_natCast,value,
      smul_inv_smul₀ ne]

end DynkinTerm

theorem finiteDegree (count : ℕ → ℕ) (n : ℕ) :
    ((fun i : Σ d, Fin (count d) => i.1) ⁻¹' {n}).Finite := by
  apply (Set.finite_range (fun i : Fin (count n) => (⟨n,i⟩ : Σ d, Fin (count d)))).subset
  rintro ⟨d,i⟩ hd
  change d = n at hd
  subst d
  exact ⟨i,rfl⟩

end Q473Plus.Exact
