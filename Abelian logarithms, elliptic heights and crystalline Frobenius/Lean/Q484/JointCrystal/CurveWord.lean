import Q484.JointCrystal.CurveCancel
import Q484.JointCrystal.MarkStablePrimes
import Q484.Height.WordReduction
import Q484.JointCrystal.StoppedComparison

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper
variable {I J G : Type} [Group G] [Fintype (Col I J)] [DecidableEq (Col I J)]
  {k p N : ℕ} [Fact p.Prime]

def curveTests (i j : J → I) (e : ℤ) (k : ℕ) (F : Set (FrameWord I J k → ℤ))
    (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ∀ [Fact p.Prime],
    (∀ u c, ∀ x ∈ equationSpace (ZMod p) F,
      modTensor p (markFieldMatrix i j (e : ZMod p) 1 u c) x ∈ equationSpace (ZMod p) F) ∧
    ∀ a, pureLift F p a

theorem curve_word (i j : J → I) (e : ℤ) (F : Set (FrameWord I J k → ℤ))
    (h : p ∣ N) (ρ : G →* CoordinateAut (Col I J) N)
    (stable : ∀ g : G, ∀ x ∈ equationSpace (ZMod p) F,
      reduceRepresentation h (wordRepresentation k ρ) g x ∈ equationSpace (ZMod p) F)
    (n : ZMod p) (hn : n ≠ 0)
    (marks : ∀ u c, ∃ g : G, ∀ x,
      reduceRepresentation h (wordRepresentation k ρ) g x =
        modTensor p (markFieldMatrix i j (e : ZMod p) n u c) x)
    (cols : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), A.det = 1 → ∃ g : G,
      let M := LinearMap.toMatrix' (reduceRepresentation h ρ g).toLinearMap
      M .scalar .scalar = 1 ∧
      (∀ r s, pureColumn s → s ≠ .scalar → M r s = pureColMatrix A r s) ∧
      (∀ r, pureColumn r → M r .scalar = pureColMatrix A r .scalar)) :
    (∀ u c, ∀ x ∈ equationSpace (ZMod p) F,
      modTensor p (markFieldMatrix i j (e : ZMod p) 1 u c) x ∈ equationSpace (ZMod p) F) ∧
    ∀ a, pureLift F p a := by
  have hm : ∀ u c, ∀ x ∈ equationSpace (ZMod p) F,
      modTensor p (markFieldMatrix i j (e : ZMod p) 1 u c) x ∈ equationSpace (ZMod p) F := by
    intro u c x hx
    obtain ⟨g,hg⟩ := marks u (fun a => c a * n)
    have he : markFieldMatrix i j (e : ZMod p) n u (fun a => c a * n) =
        markFieldMatrix i j (e : ZMod p) 1 u c := by
      apply Matrix.ext_of_mulVec_single
      intro a
      rw [markFieldMatrix_mulVec,markFieldMatrix_mulVec]
      funext r
      cases r <;> simp [markFieldAct,← mul_assoc,hn]
    have hh := stable g x hx
    rw [hg x,he] at hh
    exact hh
  refine ⟨hm,?_⟩
  ·
    intro b
    obtain ⟨g,h₀,hcol,hrow⟩ := cols _ (fiveShears_det (fun t => (b t : ZMod p)))
    refine pureLift_of_columns i j (e : ZMod p) F hm b _ ?_ h₀ hcol hrow
    · intro x hx
      have hh := stable g x hx
      rw [wordRepresentation_reduce] at hh
      exact hh

theorem physical_of_curveTests [Finite I] [Finite J] {K : Type} [Field K] [CharZero K]
    (i j : J → I) (e : ℤ) (mp : MarkIndex I J → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I J → ℂ)
    (he : U.det = V.det) (hu : U.det ≠ 0)
    (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t)
    (cmp : StoppedComparison (curveTests i j e) mp B U x) : PhysicalByDegree mp B U := by
  refine physical_of_stopped _ i j (e : ℂ) mp B U V x he hu hx ?_ cmp
  intro d
  obtain ⟨q,hq⟩ := marksStable_of_primes i j e d
  refine ⟨Fintype.card (FrameWord I J d) + 1,q,?_⟩
  intro E S l hf hp hc hact
  exact ⟨hq E l S hp hf (by rwa [add_comm,mul_comm l]) (fun p h _ => (hact p h).1),
    fun p h _ => (hact p h).2⟩

end Q484.JointCrystal

