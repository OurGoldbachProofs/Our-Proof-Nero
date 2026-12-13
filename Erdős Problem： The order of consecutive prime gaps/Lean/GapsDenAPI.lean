import GapsDenSuccess
import GapsDenExtra
import GapsDenSecond
import GapsBlocks
open Finset Filter
open scoped Classical
namespace Gaps.Density

def Eligible (K y : ℕ) (H : Finset ℕ) :=
  H ∈ (range (y+1)).powersetCard K ∧
    ∃ h : Fin K → ℕ, StrictMono h ∧ H = univ.image h ∧ Admissible h

def Estimates (m K : ℕ) : Prop :=
  ∃ a C D : ℝ, 0 < a ∧ 0 < C ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
  ∀ y : ℕ, 0 < y → (y:ℝ) ≤ Real.log N →
  ∃ (A : Finset ℕ → ℝ) (w : Finset ℕ → ℕ → ℝ),
    (∀ U, 0 ≤ A U) ∧
    (∀ d ≤ 2*K, ∑ U ∈ (range (y+1)).powersetCard d, A U ≤ D * (y:ℝ)^d) ∧
    (∀ H, Eligible K y H → ∀ h : Fin K → ℕ, StrictMono h → H = univ.image h →
      ∃ b : ℝ, a*N / Real.log N ^ K ≤ b ∧ ∃ μ, Moments m N h μ ∧
        ∀ n ∈ Ioc N (2*N), w H n = b * μ n) ∧
    (∀ H, Eligible K y H → ∀ H', Eligible K y H' →
      ∑ n ∈ Ioc N (2*N), w H n * w H' n ≤
      C * N * A (H ∪ H') / Real.log N ^ (H ∪ H').card) ∧
    (∀ H, Eligible K y H → ∀ t ∈ range (y+1) \ H, ∑ n ∈ Ioc N (2*N),
      (if Nat.Prime (n+t) then w H n else 0) ≤ C * N * A (insert t H) / Real.log N ^ (K+1))

theorem event_lower {m K N y : ℕ} (hm : 400*3 ≤ m) (hK : 0 < K) (hl : 0 < Real.log N)
    {a b : ℝ} (ha : 0 < a) (hb : a*N / Real.log N ^ K ≤ b)
    {H : Finset ℕ} (sub : H ∈ (range (y+1)).powersetCard K)
    {h : Fin K → ℕ} (eq : H = univ.image h)
    {μ w : ℕ → ℝ} (mom : Moments m N h μ)
    (hw : ∀ n ∈ Ioc N (2*N), w n = b * μ n)
    {parts : Fin 100 → Finset (Fin K)}
    (sz : ∀ i, (parts i).card * 100 = K) (part : ∀ i, ∃! j, i ∈ parts j)
    {P : ℕ → Prop} (hit : ∀ n, Clean h n → TwoBlocks 3 parts (selected h n) → P n) :
    (∀ n ∈ Ioc N (2*N), 0 ≤ w n) ∧
    ∃ E : ℕ → Prop,
      (a*N / Real.log N ^ K * ((11/50 : ℝ)*m/K) ≤ ∑ n ∈ Ioc N (2*N), if E n then w n else 0) ∧
      ∀ n, E n → Clear H y n → P n := by
  have bp : 0 ≤ b := le_trans (by positivity) hb
  refine ⟨fun n hn => by rw [hw n hn]; exact mul_nonneg bp (mom.nonneg n),
    fun n => TwoBlocks 3 parts (selected h n),?_,?_⟩
  · refine (mul_le_mul hb (mom.blocks (k:=3) (by decide) hm hK parts sz part)
      (by positivity) bp).trans ?_
    rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro n hn
    rw [hw n hn]
    split <;> simp
  · intro n e c
    apply hit n _ e
    intro t ht hp
    have small : univ.sup h ≤ y := Finset.sup_le fun i hi =>
      Nat.le_of_lt_succ (mem_range.mp ((mem_powersetCard.mp sub).1
        (by rw [eq]; exact mem_image.mpr ⟨i,hi,rfl⟩)))
    have ht' := c t (ht.trans small) hp
    simpa [eq] using ht'
#print axioms event_lower
end Gaps.Density
