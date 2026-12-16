import Q484.CrystalFull.ManyLeft
import Q484.CrystalFull.ManyLattice

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

def leftInteger {h : ℕ} (s : σ) (z : Fin 5 → ℤ) (i j : Words σ h) : ℤ :=
  ∏ t, leftAt s (intWord z) (i t) (j t)

theorem left_cast {R : Type} [Field R] {h : ℕ} (s : σ) (z : Fin 5 → ℤ)
    (i j : Words σ h) :
    (leftInteger s z i j : R) = ∏ t, leftAt s
      (fiveShears (fun k => (z k : R))) (i t) (j t) := by
  rw [leftInteger, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro t _
  simp only [leftAt,leftFamily,Matrix.of_apply,oneFactor]
  split
  · split
    · exact intWord_cast _ _ _
    · simp [Matrix.one_apply]
  · exact Int.cast_zero

def leftTate (p : Nat.Primes) (g : L ≃ₐ[K] L) {h : ℕ}
    (x : Words σ h → ZMod p.val) (i : Words σ h) : ZMod p.val :=
  ∑ l, (∏ t, leftFamily (fun b => (reducedPair d p b g).val) (i t) (l t)) * x l

theorem left_stable {h : ℕ} {J D : Type}
    (v : J → Words σ h → ℤ) (a : D → Words σ h → ℤ)
    (W : Submodule ℂ (Words σ h → ℂ))
    (gen : W = Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))))
    (eqs : ∀ y, y ∈ W ↔ ∀ t, ∑ i, (a t i : ℂ) * y i = 0)
    (S : Finset ℕ) (prime : ∀ r ∈ S, Nat.Prime r)
    (good : ∀ r, ∀ hr : r ∈ S, GoodPlace d ⟨r,prime r hr⟩)
    (stable : ∀ r, ∀ hr : r ∈ S, ∀ (g : L ≃ₐ[K] L) (j : J),
      leftTate d ⟨r,prime r hr⟩ g (fun i => (v j i : ZMod r)) ∈
        Submodule.span (ZMod r) (Set.range (fun j i => (v j i : ZMod r))))
    (s : σ) (z : Fin 5 → ℤ)
    (small : ∀ t j, |∑ i, a t i * (∑ l, leftInteger s z i l * v j l)| < (2 : ℤ) ^ S.card)
    (x : Words σ h → ℂ) (hx : x ∈ W) :
    tensorOp (2*h) (leftAt s (fiveShears (fun k => (z k : ℂ)))) x ∈ W := by
  have test (p : ℕ) (hr : p ∈ S) (j : J) : ∃ c : J →₀ ZMod p, ∀ i : Words σ h,
      (∑ l, (leftInteger s z i l : ZMod p) * (v j l : ZMod p)) =
        ∑ t ∈ c.support, c t * (v t i : ZMod p) := by
    letI : Fact p.Prime := ⟨prime p hr⟩
    let q : Nat.Primes := ⟨p,prime p hr⟩
    let A := fiveShears (fun k => (z k : ZMod p))
    obtain ⟨g,hg,he⟩ := good p hr s (fun k => (z k : ZMod p))
    have eq : (fun b => (reducedPair d q b g).val) = oneFactor s A := by
      funext b
      unfold oneFactor
      split
      · rename_i h
        subst b
        exact hg
      · rename_i h
        rw [he b h]
        rfl
    have hm := stable p hr g j
    rw [← Finsupp.range_linearCombination] at hm
    obtain ⟨c,hc⟩ := hm
    refine ⟨c,fun i => ?_⟩
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,leftTate,eq,left_cast,leftAt,A,q] using congrFun hc.symm i
  have hy := stable_of_many_primes S prime W v a (leftInteger s z) gen eqs test small x hx
  simp only [left_cast] at hy
  exact hy

end
end Q484.CrystalFull

