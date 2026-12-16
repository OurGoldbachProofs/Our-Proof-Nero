import Q473Plus.Lie.LocalChart
namespace Q473Plus.Lie.Greenberg

inductive Expression (A : Type) where
  | zero
  | entry (a : A)
  | plus (u v : Expression A)
  | scale (a : A) (u : Expression A)
  deriving Encodable

namespace Expression
variable {A : Type} [CommRing A] [DecidableEq A] (F : Finset A)

def value : Expression A → A
  | zero => 0
  | entry a => if a ∈ F then a else 0
  | plus u v => value u + value v
  | scale a u => a * value u

theorem mem (u : Expression A) : value F u ∈ Ideal.span (F : Set A) := by
  induction u with
  | zero => exact Submodule.zero_mem _
  | entry a =>
    rw [value]
    split
    · exact Ideal.subset_span (by assumption)
    · exact Submodule.zero_mem _
  | plus u v hu hv => exact Submodule.add_mem _ hu hv
  | scale a u hu => exact Ideal.mul_mem_left _ a hu

theorem express {a : A} (ha : a ∈ Ideal.span (F : Set A)) :
    ∃ u, value F u = a := by
  induction ha using Submodule.span_induction with
  | mem a h => exact ⟨entry a,if_pos h⟩
  | zero => exact ⟨zero,rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨plus u v,rfl⟩
  | smul a b _ hb =>
    obtain ⟨u,rfl⟩ := hb
    exact ⟨scale a u,rfl⟩

theorem clear {B : Type*} [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B]
    (hm : ∀ a ∈ M, ∃ n : ℕ, 0 < n ∧ a = n)
    {a : A} (ha : algebraMap A B a ∈ rational (algebraMap A B) F) :
    ∃ n : ℕ, ∃ u, value F u = ((n+1 : ℕ) : A) * a := by
  rw [rational,← Ideal.map_span,IsLocalization.algebraMap_mem_map_algebraMap_iff M B] at ha
  obtain ⟨d,hd,ha⟩ := ha
  obtain ⟨n,hn,rfl⟩ := hm d hd
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨n,express F ha⟩

theorem deep {R : Type*} [CommRing R] (ev : A →+* R) (p : R) (k : ℕ)
    (hx : ∀ a ∈ F, p^k ∣ ev a) (u : Expression A) : p^k ∣ ev (value F u) := by
  induction u with
  | zero => rw [value,map_zero]; exact dvd_zero _
  | entry a =>
    rw [value]
    split
    · exact hx _ (by assumption)
    · rw [map_zero]; exact dvd_zero _
  | plus u v hu hv => rw [value,map_add]; exact dvd_add hu hv
  | scale a u hu => rw [value,map_mul]; exact dvd_mul_of_dvd_right hu _

end Expression
end Q473Plus.Lie.Greenberg
