import Q484.Spectral.WeightedChain
import Q484.Spectral.PathSplit

namespace Q484.Spectral

def transferOutput (s d : ℕ) : ExtendedSites s → Type
  | .inl (.inl _) => EndIndex s d
  | .inl (.inr _) => Fin 2
  | .inr _ => Unit

instance transferOutputFinite (s d : ℕ) (i : ExtendedSites s) : Fintype (transferOutput s d i) := by
  rcases i with ((i | i) | i) <;> unfold transferOutput <;> infer_instance

def outputCopies (s d t : ℕ) : ∀ i : ExtendedSites s,
    extendedBasis s d t i → Fin t → transferOutput s d i
  | .inl (.inl _), x => x
  | .inl (.inr _), x => x
  | .inr _, _ => fun _ => ()

abbrev transferInput (s d : ℕ) (C H : Type) (i : ExtendedSites s) :=
  pathState s C H i × (transferOutput s d i × pathState s C H i)

abbrev LocalWord (s d : ℕ) := (i : ExtendedSites s) → transferOutput s d i

def wordAt {s d : ℕ} (u : LocalWord s d) : Fin s → Fin 2 := fun i => u (.inl (.inr i))

def leftWord {s d : ℕ} (u : LocalWord s d) : EndIndex s d := u (.inl (.inl 0))

def rightWord {s d : ℕ} (u : LocalWord s d) : EndIndex s d := u (.inl (.inl 1))

noncomputable def chainOutput {s d t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : (Fin s → Fin 2) → ℕ → Matrix ι ι ℂ)
    (R : Matrix ι (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) ι ℂ) :
    SiteTensor s d t := fun y => ∏ k : Fin t,
      (L * gaugeProduct (M (fun j => y (.inr j) k)) s * R) (y (.inl 1) k) (y (.inl 0) k)

end Q484.Spectral
