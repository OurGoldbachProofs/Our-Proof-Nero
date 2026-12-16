import Q484.ThetaPlace.SinglePresented

namespace Q484.QuantTheta
open Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

def moving (θ : ℝ) {G : Type} {d k m : ℕ}
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m ^ k)))
    (g : G → (Matrix (Fin d) (Fin d) (ZMod (m ^ k)))ˣ)
    (direction : Fin d → ℂ) (D η : ℝ) (γ : G) : Prop :=
  ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ),
    Q484.ThetaPlace.satisfies θ (relabelGroup (g γ) S) D η W ∧
    Metric.infDist
      (WithLp.toLp 2 (fun j : Fin k → Fin d => ∏ r, direction (j r)) :
        EuclideanSpace ℂ (Fin k → Fin d))
      (complexSpace W : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤
        (2 : ℝ) ^ (-2 * ((m : ℝ) * D ^ ((1+θ) * exponent d k)))

/-- A concrete presentation of the measured sample at a prescribed direction
and subgroup. The rational subspace is selected only after this data is fixed. -/
def PhysicalAt (θ : ℝ) (k₁ d r m : ℕ) (D E z initial : ℝ)
    (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (S : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
    (direction : (Fin k₁ → Fin d) → ℂ)
    {H b N₀ s₀ : ℕ} (sample₀ : SliceArray H b N₀ s₀ ℂ) : Prop :=
  ∀ result : ∀ {n b N s : ℕ}, SliceArray n b N s ℂ → Prop,
  (    let R₁ := smoothR m
    let α := Fin k₁
    let a₀ := exponent d k₁
    let n := d^k₁
    let J := ⌈(m:ℝ)*R₁^20⌉₊
    let J₀ := jetOrder m
    let N := m^k₁
    let count := ⌈(X m)^3⌉₊
    let β := Fin count
    let k := k₁*(count*d)
    ∀ {Ξ G : Type} [Group G] [Fintype G] [DecidableEq G] [NeZero N] [Nonempty β]
    (s : Ξ → ℤ),
    let P := (m:ℝ)*D^((1+θ)*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let cap := (2:ℝ)^(Q*R₁^z)
    let W₀ := (α × β → JetIndex d J₀)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ (Z : Ξ → Matrix X X ℂ)
    (hindex : S.index = m)
    (shift : Ξ → Prop) (reg : Ξ → α × β)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ)
    (hem : globalFullTransform M₀ h = direction)
    (hdir : ∀ g, ‖h g‖ ≤ (m:ℝ)^power)
    (hM : ∀ t j l, ‖M₀ t j l‖ ≤ (m:ℝ)^power)
    (hD : ∀ t j l, ‖D' t j l‖ ≤ (m:ℝ)^power)
    (e : Fin k ≃ α × β × Fin d) (B : ℕ) (hB : 1 ≤ B)
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r))
    (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (enum : Fin n ≃ (α → Fin d))
    (hside : (B:ℝ) ≤ P*R₁^C)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    {Cell : Type} (cell : α × β → JetIndex d J₀ × G → Cell)
    (mat : Ξ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
    (hdiam : ∀ r p q, cell r p = cell r q → ∀ j,
      (singleFreq (qG r) p j - singleFreq (qG r) q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell (reg l) i = cell (reg l) j)
    (hmat : ∀ l i j, ‖mat l i j‖ ≤ 2^(P*R₁^C))
    (left : ∀ l, shift l →
      let U := simplexSampleU (RingHom.id ℂ) (χ (reg l)) J₀ (M₀ (reg l).1) (qG (reg l))
      let V := simplexSampleD (RingHom.id ℂ) (χ (reg l)) J₀ (D' (reg l).1) (qG (reg l))
      ∃ Z₀ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      Z l = originalShift T₁ Y₁ (reg l) Z₀ ∧ Z₀ - U * mat l * V = L + E₀ ∧
      (L.rank:ℝ) ≤ K*(R₁^30)⁻¹*Fintype.card (JetIndex d J₀ × G) ∧
      ∀ p j, ‖E₀ p j‖ ≤ (2:ℝ)^(-(P*R₁^(target.elim 2 (fun t => max (E+3) t + 4)))))
    (right : ∀ l, ¬ shift l →
      let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
      Z l = globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
        (fun i j => (s l : ℂ) * E i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s l) qG x.val)),
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let total := n*F₁.card
    let steps := gridS k₁ m
    ∀ (sample : SliceArray H₀ total N steps ℂ)
    (terms : Fin (total*steps) × Bool → List (ℂ × List Ξ))
    (corr : Fin (total*steps) × Bool → Matrix X X ℂ)
    (out : Matrix (sliceEndpoint H₀ total N steps) X ℂ)
    (input : Matrix X (sliceEndpoint H₀ total N steps) ℂ)
    (read : sample = sliceMatrix (fun t => station Z (terms t) + corr t) word out input)
    (hterms : ∀ t, ((terms t).length : ℝ) ≤ 3 * R₁)
    (hlen : ∀ t, ∀ w ∈ terms t, w.2.length ≤ r)
    (hcoef : ∀ t, ∀ w ∈ terms t, ‖w.1‖ ≤ cap)
    (hc : ∀ t x y, ‖corr t x y‖ ≤ cap)
    (ho : ∀ x y, ‖out x y‖ ≤ cap) (hi : ∀ x y, ‖input x y‖ ≤ cap)
    (hZ : ∀ l x y, ‖Z l x y‖ ≤ cap)
    (hcorr : ∀ t, ((corr t).rank : ℝ) ≤ initial * Fintype.card X),
    result sample) → result sample₀

/-- Reinsert a rational subspace satisfying the covolume and distance tests
for the given subgroup and the very same transformed direction. -/
theorem PhysicalAt.single {θ : ℝ} {k d r m : ℕ} {D η E z initial : ℝ}
    {target : Option ℝ} {power : ℕ} {K C : ℝ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
    {direction : (Fin k → Fin d) → ℂ}
    {H b N₀ s₀ : ℕ} {sample₀ : SliceArray H b N₀ s₀ ℂ}
    (p : PhysicalAt θ k d r m D E z initial target power K C S direction sample₀)
    (W : Submodule ℚ ((Fin k → Fin d) → ℚ)) (hw : Q484.ThetaPlace.satisfies θ S D η W)
    (hdist : Metric.infDist (WithLp.toLp 2 direction)
      (complexSpace W : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤
      target.elim ((2:ℝ)^(-2*((m:ℝ)*D^((1+θ)*exponent d k))))
        (fun t => (2:ℝ)^(-(((m:ℝ)*D^((1+θ)*exponent d k))*smoothR m^(max (E+3) t + 2 + 1))))) :
    Q484.ThetaPlace.SinglePresented θ k d r m D η E z initial target power K C sample₀ := by
  intro result run
  refine p result ?_
  intro R₁ α a₀ n J J₀ N count β k' Ξ G _ _ _ _ _ s P Q cap W₀ P₁ F₁ I₁ Y₁ T₁ X
    Z hindex shift reg M₀ D' hDM h hem hdir hM hD e B hB qG hqG χ hχ enum hside
    l₀ hsign Cell cell mat hdiam hcell hmat left right H₀ total steps sample terms
    corr out input read hterms hlen hcoef hc ho hi hZ hcorr
  rw [← hem] at hdist
  exact run S s Z hindex shift reg M₀ D' hDM h W hw hdist hdir hM hD e B hB
    qG hqG χ hχ enum hside l₀ hsign cell mat hdiam hcell hmat left right
    sample terms corr out input read hterms hlen hcoef hc ho hi hZ hcorr

end Q484.QuantTheta

