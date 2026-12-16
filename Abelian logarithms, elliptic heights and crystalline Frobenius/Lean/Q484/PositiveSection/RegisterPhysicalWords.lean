import Q484.PositiveSection.RegisterPhysicalDirect

namespace Q484.PositiveSection
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Q484.Main Q484.Upper
open Q484.Smooth Q484.Stopping Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open Q484.MovingCompare Filter Matrix
open scoped Classical Fin.CommRing
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem registerPhysicalWords {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d₀ g cc n : ℕ)
    (hd : k+180 ≤ d₀+2+(62*(g+1)+4)+130) :
    ∀ᶠ i in atTop, RegisterPhysicalWords (m i) k d₀ g cc n := by
  refine (registerPhysicalDirect scale hk d₀ g cc n hd).mono ?_
  intro i run
  unfold RegisterPhysicalWords
  intro R a w₀ W J J₀ β d N G Y P₁ F₁ nz K T _ _ d' S₀ slot Ξ F raw U χ₀ ζ w
    hχ hζ hw hw' e₀ P₀ χ Q₀ A B I hcard hU hwords
  have h := run (K := K) (T := T) (d' := d') S₀ slot raw U χ₀ ζ w hχ hζ hw hw' hcard hU @hwords
  refine ⟨globalBlocks (fun _ : Subtype P₀ =>
    globalShiftJointField (G := G) B (fun _ : Fin k × β => U)), ?_, ?_⟩
  · convert h.1 using 1 <;> congr! <;> try apply Subsingleton.elim
  intro n' l' x digits hlen
  convert h.2 (n' := n') (l' := l') x digits hlen using 1 <;> congr! <;> try apply Subsingleton.elim
  all_goals subst_vars <;> congr! <;> try apply Subsingleton.elim

end Q484.PositiveSection
#print axioms Q484.PositiveSection.registerPhysicalWords

