import Q484.Spectral.Identity
import Q484.Spectral.Supremum
import Q484.Spectral.Nonnegative

namespace Q484.Spectral

abbrev ChainSites (s : ℕ) := Fin 2 ⊕ Fin s

def siteBasis (s d t : ℕ) : ChainSites s → Type
  | .inl _ => Fin t → ((Fin s → Fin 2) × Fin d)
  | .inr _ => Fin t → Fin 2

instance siteBasisFinite (s d t : ℕ) (i : ChainSites s) : Fintype (siteBasis s d t i) := by
  cases i <;> unfold siteBasis <;> infer_instance

/-- Group precisely the legs meeting at one station, separately for
each endpoint and each bit. -/
def groupLegs (s d t : ℕ) :
    ChainEntries s d t ≃ ((i : ChainSites s) → siteBasis s d t i) where
  toFun x
    | .inl j => fun k => ((x k).1 j.succ, (x k).2 j)
    | .inr i => fun k => (x k).1 0 i
  invFun y k := (Fin.cases (fun i => y (.inr i) k)
    (fun j => (y (.inl j) k).1), fun j => (y (.inl j) k).2)
  left_inv x := by
    funext k
    apply Prod.ext
    · funext j
      fin_cases j <;> rfl
    · rfl
  right_inv y := by
    funext i
    cases i with
    | inl j =>
      funext k
      fin_cases j <;> rfl
    | inr i => rfl

noncomputable def grouped (s d t : ℕ) (Y : ChainEntries s d t → ℝ)
    (x : (i : ChainSites s) → siteBasis s d t i) : ℂ :=
  Y ((groupLegs s d t).symm x)

theorem grouped_ne_zero {s d t : ℕ} {Y : ChainEntries s d t → ℝ}
    (h : Y ≠ 0) : grouped s d t Y ≠ 0 := by
  intro eq
  apply h
  funext x
  simpa [grouped] using congrFun eq (groupLegs s d t x)

theorem grouped_identity (s d t : ℕ) (x : (i : ChainSites s) → siteBasis s d t i) :
    grouped s d t (identityPower s d t) x = 1 ↔
      ∀ k, (x (.inl 0) k).1 = (fun i => x (.inr i) k) ∧
        (x (.inl 1) k).1 = (fun i => x (.inr i) k) ∧
        (x (.inl 1) k).2 = (x (.inl 0) k).2 := by
  unfold grouped
  rw [Complex.ofReal_eq_one, identityPower_slice]
  rfl

end Q484.Spectral
