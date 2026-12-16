import Q484.JointCrystal.JetSample
import Q484.Height.KummerImage

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Matrix
variable {I J G K : Type} [Field K]

noncomputable def markCross (fst snd : J → I) (e : K) (u : I → K × K) :
    Cross I J K where
  toFun x j := e * (x (fst j, 0) * (u (snd j)).2 - x (fst j, 1) * (u (snd j)).1)
  map_add' := by intros; funext j; simp; ring
  map_smul' := by intros; funext j; simp; ring

theorem translate_of_heisenberg [LinearOrder I] [Fintype I] [Group G]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e n : K) (he : e ≠ 0) (hn : n ≠ 0) (ht : (2 : K) ≠ 0)
    (ρ : G →* Equiv.Perm (Col I (PairIndex I) → K))
    (lifts : ∀ u : I → K × K, ∃ (g : G) (c : PairIndex I → K),
      ∀ x, ρ g x = heisenberg e n u c x)
    (B : G → Matrix (Col I (PairIndex I)) (Col I (PairIndex I)) K)
    (conjugate : ∀ g w, B g *ᵥ markRescale n w = markRescale n (ρ g w))
    (m : MarkIndex I (PairIndex I) → K) :
    ∃ τ d, B τ = jetMatrix 1 m d := by
  let u : I → K × K := fun i => (-m (.inl (i, 0)), -m (.inl (i, 1)))
  let c : PairIndex I → K := fun j => -m (.inr j) * n
  obtain ⟨g, hg⟩ := heisenberg_full e n he hn ht ρ lifts u c
  refine ⟨g, markCross (fun p : PairIndex I => p.val.1) (fun p => p.val.2) e u, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨x, hx⟩ := rescale_surjective n hn (Pi.single i (1 : K))
  rw [← hx, conjugate, hg, heisenberg, mark_rescale_action _ _ e n hn, jetMatrix,
    LinearMap.toMatrix'_mulVec]
  funext a
  cases a with
  | log j t => fin_cases t <;> simp [jetMap, markFieldAct, u]
  | center j =>
    simp [jetMap, markFieldAct, markCross, logPart, c]
    field_simp
    ring
  | _ => simp [jetMap, markFieldAct]

end Q484.JointCrystal
