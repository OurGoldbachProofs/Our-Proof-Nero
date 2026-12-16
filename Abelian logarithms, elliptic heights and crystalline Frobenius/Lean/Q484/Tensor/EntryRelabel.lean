import Q484.Criterion.RelabelTrace
import Q484.Spectral.Identity

namespace Q484.Tensor

open NumberField Criterion Spectral

variable {I J : Type} {s d t : ℕ}

/-- Interleave the two streams, applying the same station labelling at every site. -/
def stationEntries (t : ℕ)
    (e : I × J ≃ ((Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d))) :
    ((Fin t → I) × (Fin t → J)) ≃ ChainEntries s d t where
  toFun x k := e (x.1 k, x.2 k)
  invFun x := (fun k => (e.symm (x k)).1, fun k => (e.symm (x k)).2)
  left_inv := by intro x; simp
  right_inv := by intro x; funext k; simp

abbrev StationStreams (s d t : ℕ) :=
  (Fin t → Fin 3 → Fin s → Fin 2) × (Fin t → Fin 2 → Fin d)

def streamEntries (s d t : ℕ) : StationStreams s d t ≃ ChainEntries s d t :=
  stationEntries t (Equiv.refl _)

theorem streamIdentity (x : StationStreams s d t) :
    identityPower s d t (streamEntries s d t x) = 1 ↔
      ∀ k, x.1 k 1 = x.1 k 0 ∧ x.1 k 2 = x.1 k 0 ∧ x.2 k 1 = x.2 k 0 :=
  identityPower_slice _ _ _ _

variable {K : Type*} [Field K] {fp : K} {F : Type} [Field F] [NumberField F]
    {q : ℕ} {R : Ideal (RingOfIntegers F) → Subring F}

def streamLocalData (B : LocalData fp F (StationStreams s d t) q R) :
    LocalData fp F (ChainEntries s d t) q R :=
  B.reindex (streamEntries s d t).symm

@[simp] theorem streamOriginal (B : LocalData fp F (StationStreams s d t) q R)
    (x : ChainEntries s d t) :
    (streamLocalData B).originalVector x =
      B.originalVector (fun k => (x k).1, fun k => (x k).2) := rfl

@[simp] theorem streamSample (B : LocalData fp F (StationStreams s d t) q R)
    (v : Ideal (RingOfIntegers F)) (i : B.L) (x : ChainEntries s d t) :
    (streamLocalData B).sampleVector v i x =
      B.sampleVector v i (fun k => (x k).1, fun k => (x k).2) := rfl

def stationLocalData (B : LocalData fp F ((Fin t → I) × (Fin t → J)) q R)
    (e : I × J ≃ ((Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d))) :
    LocalData fp F (ChainEntries s d t) q R :=
  B.reindex (stationEntries t e).symm

theorem stationLocalData_values [Fintype I] [Fintype J]
    (B : LocalData fp F ((Fin t → I) × (Fin t → J)) q R)
    (e : I × J ≃ ((Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d)))
    (v : Ideal (RingOfIntegers F)) (i : B.L) (x : ChainEntries s d t) :
    (stationLocalData B e).originalVector x =
      B.originalVector (fun k => (e.symm (x k)).1, fun k => (e.symm (x k)).2) ∧
    (stationLocalData B e).sampleVector v i x =
      B.sampleVector v i (fun k => (e.symm (x k)).1, fun k => (e.symm (x k)).2) :=
  ⟨rfl, rfl⟩

end Q484.Tensor

