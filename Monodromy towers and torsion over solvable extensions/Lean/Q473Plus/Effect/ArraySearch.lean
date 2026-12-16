import Q473Plus.Effect.MonicWitness
namespace Q473Plus.Effect
variable {K I N : Type} [Field K] [Fintype I] [DecidableEq K] [DecidableEq N]

def monicCheck (x : K) (k : ℕ) : Prop :=
  let n := k.unpair.1
  let c := (Encodable.decode (α := Fin (n+1) → ℤ) k.unpair.2).getD 0
  x^(n+1) = ∑ i ∈ Finset.range (n+1), ((if h : i < n+1 then c ⟨i,h⟩ else 0 : ℤ) : K) * x^i

instance (x : K) (k : ℕ) : Decidable (monicCheck x k) := by unfold monicCheck; infer_instance

theorem monic_code [CharZero K] {x : K} (h : IsIntegral ℤ x) : ∃ k, monicCheck x k := by
  obtain ⟨n,c,e⟩ := integral_equation h
  refine ⟨Nat.pair n (Encodable.encode (fun i : Fin (n+1) => c i)),?_⟩
  unfold monicCheck
  rw [Nat.unpair_pair]
  dsimp only
  rw [Encodable.encodek,Option.getD_some]
  rw [e]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

def arraySearch [CharZero K] [Encodable I] [Encodable N] [Algebra.IsAlgebraic ℤ K] [DecidableEq I]
    (p : I → MvPolynomial N K) :
    {u : ℤ × ((Σ i, (p i).support) → ℕ) //
      u.1 ≠ 0 ∧ ∀ i, ∀ s : (p i).support, monicCheck ((u.1 : K) * (p i).coeff s.val) (u.2 ⟨i,s⟩)} := by
  let A := ℤ × ((Σ i, (p i).support) → ℕ)
  let valid := fun u : A => u.1 ≠ 0 ∧ ∀ i, ∀ s : (p i).support,
    monicCheck ((u.1 : K) * (p i).coeff s.val) (u.2 ⟨i,s⟩)
  let decode := fun k => (Encodable.decode (α := A) k).getD (0,fun _ => 0)
  have onto : Function.Surjective decode := fun u => ⟨Encodable.encode u,by simp [decode]⟩
  let check := fun u : A => decide (valid u)
  have hit : ∃ u, check u = true := by
    obtain ⟨z,hz,h⟩ := integral_array p
    choose k hk using fun i (s : (p i).support) => monic_code (h i s.val s.property)
    let g := fun t : (Σ i, (p i).support) => k t.1 t.2
    exact ⟨(z,g),decide_eq_true (show valid (z,g) from ⟨hz,hk⟩)⟩
  let sol := certificate decode onto check hit
  exact ⟨sol.val,of_decide_eq_true sol.property⟩
end Q473Plus.Effect
