import Q484.MovingCompare.ChainJet
import Q484.MovingCompare.RoundSigns

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem oneJetSigns {s d A ρ k : ℕ} {I H S : Type} [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H] {model : Entry s d → ℂ}
    {label : (Fin s → Fin 2) → ℕ → S} {B D C E : ℝ}
    (jet : JetRound model label A ρ I H B D C E)
    (hB : B ≤ 2^k) (hD : D ≤ 2^k) (hE : E ≤ 2^k) (hF : E + C ≤ 2^k)
    (hQ : (Fintype.card (RoundState A I H) : ℝ) * C ≤ 2^k)
    (bit : ∀ (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j →
      label w j.val = label w' j.val) (b : Bool) :
    ∃ c : S → Fin A → Matrix H H ℂ,
    ∃ P : S → Matrix (RoundState A I H) (Fin ρ) ℂ,
    ∃ Q : S → Matrix (Fin ρ) (RoundState A I H) ℂ,
    ∃ X : Matrix (EndIndex s d) (RoundState A I H) ℂ,
    ∃ Y : Matrix (RoundState A I H) (EndIndex s d) ℂ,
    (∀ a i x y, ‖c a i x y‖ ≤ 2^k) ∧
    (∀ a i j, ‖P a i j‖ ≤ 2^k) ∧
    (∀ a i j, ‖Q a i j‖ ≤ 2^k) ∧
    (∀ i j, ‖X i j‖ ≤ 2^k) ∧ (∀ i j, ‖Y i j‖ ≤ 2^k) ∧
    (∀ a i j, ‖(assignedBlocks (repeatedInput I (c a)) + P a * Q a) i j‖ ≤ 2^k) ∧
    (fun j => roundSign b (model j)) =
      roundChain (fun w j => assignedBlocks (repeatedInput I (c (label w j))) +
        P (label w j) * Q (label w j)) X Y := by
  obtain ⟨c,P,Q,X,Y,hc,hp,hq,hx,hy,hf,ht⟩ := jet
  let u : ↥(Finset.univ : Finset Unit) := ⟨(),Finset.mem_univ _⟩
  obtain ⟨cc,pp,qq,xx,yy,ff,tt,_⟩ := roundSigns (fun _ : Unit => model) Finset.univ k
    (fun _ => label) c P Q (fun _ => X) (fun _ => Y)
    (fun z i r t => (hc z i r t).trans hE)
    (fun z i j => (hp z i j).trans (one_le_pow₀ (by norm_num)))
    (fun z i j => (hq z i j).trans hQ)
    (fun _ i j => (hx i j).trans hB) (fun _ i j => (hy i j).trans hD)
    (fun z i j => (hf z i j).trans hF) (fun _ => ht) (fun _ => bit)
  refine ⟨fun z => signBlocks c (z,b),fun z => signMatrix P (z,b),
    fun z => signMatrix Q (z,b),X.map (roundSign b),Y.map (roundSign b),
    fun z => cc (z,b),fun z => pp (z,b),fun z => qq (z,b),
    xx (u,b),yy (u,b),fun z => ff (z,b),?_⟩
  cases b
  · exact tt (u,false)
  · exact tt (u,true)

end Q484.MovingCompare


