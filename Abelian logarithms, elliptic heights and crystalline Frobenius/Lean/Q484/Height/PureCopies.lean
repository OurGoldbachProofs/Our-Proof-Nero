import Q484.Height.KummerImage

namespace Q484.Height
open Q484.Crystal Matrix
variable {I G K : Type} [LinearOrder I] [Group G] [Field K]

abbrev MOneCoords (I K : Type) [LinearOrder I] :=
  K × (I → K × K) × (PairIndex I → K)

abbrev PureCopies (K : Type) :=
  Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K

def mOneAct (e n : K) (u : I → K × K) (c : PairIndex I → K)
    (x : MOneCoords I K) : MOneCoords I K :=
  (x.1, fun i => markShift n x.1 (x.2.1 i) (u i),
    fun p => markCentral e x.1 (x.2.2 p) (c p) (x.2.1 p.val.1) (u p.val.2))

def splitPureCopies (I K : Type) [LinearOrder I] :
    (Col I (PairIndex I) → K) ≃ MOneCoords I K × PureCopies K where
  toFun w := ((w .scalar, fun i => (w (.log i 0), w (.log i 1)), fun p => w (.center p)),
    Matrix.of (fun a b => w (.fixed a b)), Matrix.of (fun a b => w (.moving a b)))
  invFun x a := match a with
    | .scalar => x.1.1
    | .log i t => if t = 0 then (x.1.2.1 i).1 else (x.1.2.1 i).2
    | .center p => x.1.2.2 p
    | .fixed i j => x.2.1 i j
    | .moving i j => x.2.2 i j
  left_inv w := by
    funext a
    cases a with
    | log i t => fin_cases t <;> rfl
    | scalar => rfl
    | center => rfl
    | fixed => rfl
    | moving => rfl
  right_inv x := by
    rcases x with ⟨⟨s,v,z⟩,A,B⟩
    rfl

def withPureCopies (ρ : G →* Equiv.Perm (MOneCoords I K)) :
    G →* Equiv.Perm (Col I (PairIndex I) → K) where
  toFun g := (splitPureCopies I K).trans
    (((ρ g).prodCongr (Equiv.refl (PureCopies K))).trans (splitPureCopies I K).symm)
  map_one' := by
    apply Equiv.ext
    intro w
    rw [map_one]
    exact (splitPureCopies I K).symm_apply_apply w
  map_mul' g h := by
    apply Equiv.ext
    intro w
    rw [map_mul]
    let F := splitPureCopies I K
    change F.symm (ρ g (ρ h (F w).1), (F w).2) =
      F.symm (ρ g (F (F.symm (ρ h (F w).1, (F w).2))).1,
        (F (F.symm (ρ h (F w).1, (F w).2))).2)
    rw [F.apply_symm_apply]

theorem pureCopies_lifts (e n : K) (ρ : G →* Equiv.Perm (MOneCoords I K))
    (lifts : ∀ u : I → K × K, ∃ (g : G) (c : PairIndex I → K),
      ∀ x, ρ g x = mOneAct e n u c x) :
    ∀ u : I → K × K, ∃ (g : G) (c : PairIndex I → K),
      ∀ w, withPureCopies ρ g w = heisenberg e n u c w := by
  intro u
  obtain ⟨g,c,h⟩ := lifts u
  refine ⟨g,c,fun w => ?_⟩
  change (splitPureCopies I K).symm
    (ρ g ((splitPureCopies I K) w).1, ((splitPureCopies I K) w).2) = _
  rw [h]
  funext a
  cases a with
  | log i t => fin_cases t <;> rfl
  | scalar => rfl
  | center => rfl
  | fixed => rfl
  | moving => rfl

end Q484.Height

