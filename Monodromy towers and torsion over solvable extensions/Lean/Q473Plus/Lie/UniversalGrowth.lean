import Q473Plus.Lie.CoordinateGrowth
namespace Q473Plus.Lie.Grid.Model
open Q473Plus.Effect.Atlas
abbrev Parameters (r : ℕ) := (Fin r × Fin r × Fin r) ⊕ Fin r
def cube (r : ℕ) (k i j : Fin r) : Formula ℤ (Parameters r) := .var (.inl (k,i,j))
def row (r : ℕ) (i : Fin r) : Formula ℤ (Parameters r) := .var (.inr i)
def universalBound (r : ℕ) (theory : Decomposition r) :=
  2 * wordBound theory (cube r) (row r) + 1

theorem universal_growth {r p : ℕ} [Fact p.Prime] (theory : Decomposition r)
    (c : Fin r → Fin r → Fin r → ℤ_[p]) (g : Fin r → ℤ_[p])
    (sk : ∀ u v, bracket c u v = -bracket c v u)
    (jac : ∀ u v w, Jac (bracket c) u v w)
    (t m k : ℕ)
    (det : ∃ y ∈ layer (bracket c) ⊤ r, ¬ (p : ℤ_[p])^(t+1) ∣ functional g y)
    (deep : ∀ y ∈ layer (bracket c) ⊤ m, (p : ℤ_[p])^k ∣ functional g y) :
    k ≤ universalBound r theory * 2^m * (t+1) := by
  let v : Parameters r → ℤ_[p] := Sum.elim (fun q => c q.1 q.2.1 q.2.2) g
  let ev : MvPolynomial (Parameters r) ℤ →+* ℤ_[p] := (MvPolynomial.aeval v).toRingHom
  have eb : op ev (cube r) = bracket c := by
    unfold op
    congr 1
    funext a i j
    simp [cube,poly,ev,v]
  have ef : vec ev (row r) = g := by
    funext i
    simp [vec,row,poly,ev,v]
  apply coordinate_growth theory (cube r) (row r) ev t m k
  · rw [equations_iff,eb]
    exact ⟨sk,jac⟩
  · rwa [eb,ef]
  · rwa [eb,ef]
end Q473Plus.Lie.Grid.Model
