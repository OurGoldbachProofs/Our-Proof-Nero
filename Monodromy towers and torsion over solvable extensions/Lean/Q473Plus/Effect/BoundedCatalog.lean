import Q473Plus.Effect.GramCatalog

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport
variable {R : Type*} [Ring R] {k : ℕ}

def gramChoices (k H : ℕ) : Finset (Fin k → Fin k → ℤ) :=
  Finset.Icc (fun _ _ => -(H : ℤ)) (fun _ _ => H)

def tripleChoices (k H : ℕ) : Finset (ProductTable k) :=
  Finset.Icc (fun _ _ _ => -(H : ℤ)) (fun _ _ _ => H)

def computedCatalog (H J k : ℕ) : Finset (ProductTable k) :=
  (gramChoices k H).biUnion fun g =>
    let G := Matrix.of g
    if h : G.det.natAbs = 0 then ∅ else
      letI : NeZero G.det.natAbs := ⟨h⟩
      (tripleChoices k J).biUnion fun T =>
        integralCatalog G.det.natAbs (G.det.natAbs ^ 2) (gramProduct G T)

theorem computed_cover (b : Fin k → R) (j : R →+ (Fin k → ℤ))
    (inj : Function.Injective j) (H J : ℕ)
    (regular : (Matrix.of fun i p => j (b p) i).det ≠ 0)
    (pair : ∀ i p, |j (b p) i| ≤ (H : ℤ))
    (triple : ∀ q l p, |j (b p * b q) l| ≤ (J : ℤ)) :
    ∃ D : Coordinates (1 : R) k, regularCoefficients D ∈ computedCatalog H J k := by
  let g := fun i p => j (b p) i
  let G := Matrix.of g
  let T : ProductTable k := fun q l p => j (b p * b q) l
  have hg : g ∈ gramChoices k H := Finset.mem_Icc.mpr
    ⟨fun i p => (abs_le.mp (pair i p)).1, fun i p => (abs_le.mp (pair i p)).2⟩
  have ht : T ∈ tripleChoices k J := Finset.mem_Icc.mpr
    ⟨fun q l p => (abs_le.mp (triple q l p)).1, fun q l p => (abs_le.mp (triple q l p)).2⟩
  have nz : G.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr regular
  letI : NeZero G.det.natAbs := ⟨nz⟩
  obtain ⟨D,hD⟩ := gram_cover b j inj G (fun _ _ => rfl) T (fun _ _ _ => rfl)
  refine ⟨D,Finset.mem_biUnion.mpr ⟨g,hg,?_⟩⟩
  dsimp only
  rw [dif_neg nz]
  exact Finset.mem_biUnion.mpr ⟨T,ht,hD⟩

end Q473Plus.Effect.RankTables
