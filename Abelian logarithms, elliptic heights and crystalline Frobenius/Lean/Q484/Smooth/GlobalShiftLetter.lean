import Q484.Smooth.JetLayers
import Q484.Smooth.SimplexSample
import Q484.Smooth.StationRecur

namespace Q484.Smooth
open Q484.Arch
noncomputable section

def globalJetOrder (G : Type) (d J : ℕ) :
    JetIndex d J × G ≃ G × ↥(jetIndices d J) where
  toFun x := (x.2,⟨x.1.val,(mem_jetIndices d J _).mpr x.1.property⟩)
  invFun x := (⟨x.2.val,(mem_jetIndices d J _).mp x.2.property⟩,x.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {G K : Type} [Fintype G] [DecidableEq G] [Group G] [Field K]
    {d N : ℕ} [NeZero N]

def globalShiftLetter (J : ℕ) (ψ : G → ℂ) (w : Fin d → ℂ) :=
  shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G)
    (stationJetCoeff ψ (fun _ => w))

theorem globalShiftLetter_column (τ : K →+* ℂ) (χ : G → G →* Kˣ) (J : ℕ)
    (M : Matrix (Fin d) (Fin d) ℂ) (q : G → Fin d → ZMod N)
    (ψ : G → ℂ) (w : Fin d → ℂ) (f g : JetIndex d J × G)
    (hp : ∀ y, simplexP τ χ y g.2 = ψ y * simplexP τ χ y f.2)
    (hz : simplexNode M (q g.2) g.1 = simplexNode M (q f.2) f.1 + w)
    (i : JetIndex d J × G) :
    (globalShiftLetter J ψ w * simplexSampleU τ χ J M q) i f =
      simplexSampleU τ χ J M q i g := by
  have hs : ∀ a ∈ jetIndices d J, ∀ b, b ≤ a → b ∈ jetIndices d J := by
    intro a ha b hb
    exact (mem_jetIndices d J b).mpr (lt_of_le_of_lt
      (Finset.sum_le_sum (fun j _ => hb j)) ((mem_jetIndices d J a).mp ha))
  refine (jetRecur (jetIndices d J) hs (globalJetOrder G d J) (Equiv.refl G)
    (fun y (x : JetIndex d J × G) => simplexP τ χ y x.2)
    (fun _ x => simplexNode M (q x.2) x.1) ψ (fun _ => w) i f).trans ?_
  change simplexP τ χ i.2 f.2 * ψ i.2 * _ =
    simplexP τ χ i.2 g.2 * jetCoeff (simplexNode M (q g.2) g.1) i.1.val
  rw [hp,hz,add_comm _ w,mul_comm (ψ _)]
  rfl

end
end Q484.Smooth
