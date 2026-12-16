import Q484.TraceNext.LocalMain
import Q484.TraceNext.LocalGrid
import Q484.TraceNext.Rectangular

namespace Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Compression Q484.Readout Q484.General Q484.ExtensionsFull
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ}
    {q : Fin n₀ → ℕ} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

local notation "Core₀" => (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N)))
local notation "A₀" => ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))
local notation "Rep₀" => (↥full → Fin (tileRows d₀ (∏ i, q i)))
local notation "State₀" => ((Core₀ × A₀) × Rep₀)

/-- Install one common grid on every station and retain the exact padded
dimensions for the dimension inequalities. -/
theorem localChain {H m₁ N₁ s U r : ℕ} {B Y R weight δ : ℝ}
    (sample : SliceArray H m₁ N₁ s ℂ)
    (Z : Ξ → Matrix X X ℂ) (terms : Fin (m₁*s) × Bool → List (ℂ × List Ξ))
    (corr : Fin (m₁*s) × Bool → Matrix X X ℂ)
    (out : Matrix (sliceEndpoint H m₁ N₁ s) X ℂ) (input : Matrix X (sliceEndpoint H m₁ N₁ s) ℂ)
    (read : sample = sliceMatrix (fun t => station Z (terms t) + corr t) word out input)
    (err fee n : ℕ) (P b : ℝ)
    (hX : (Fintype.card X : ℝ) ≤ B)
    (ht : ∀ t, ((terms t).length : ℝ) ≤ 3 * R)
    (hlen : ∀ t, ∀ w ∈ terms t, w.2.length ≤ r)
    (hw : ∀ t, ∀ w ∈ terms t, ‖w.1‖ ≤ B)
    (hc : ∀ t x y, ‖corr t x y‖ ≤ B)
    (ho : ∀ x y, ‖out x y‖ ≤ B) (hi : ∀ x y, ‖input x y‖ ≤ B)
    (hZ : ∀ l x y, ‖Z l x y‖ ≤ B-δ)
    (split : ∀ l, ∃ L E : Matrix X X ℂ, Z l = u.U₀ l + L + E ∧ L.rank ≤ err ∧
      (∀ a c, ‖u.U₀ l a c‖ ≤ Y) ∧ ∀ a c, ‖E a c‖ ≤ δ)
    (hbound : u.bound ≤ Y) (hcost : ∀ l, u.cost l ≤ fee)
    (hP : 0 ≤ P) (hb : 2 ≤ b) (hB : B ≤ b) (hR : 3 * R ≤ b)
    (hoff : ∀ ξ l i w a, (u.x ξ l i w a).natAbs ≤ n)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (hs : ∀ w a p, (u.scalar w a p).re = 0)
    (hleft : ∀ ξ L, u.letter ξ = .inl L → ∀ i j, ‖L i j‖ ≤ b)
    (hright : (Fintype.card ((↥full → D) × (W × (Fin k → Fin N))) : ℝ) *
      (max 1 ((fullᶜ).card * ((Fintype.card κ : ℝ) * ((n : ℝ) * P)))) ^ J ≤ b)
    (hd : (Fintype.card Core₀ : ℝ) ≤ b) (hy : b^(2*r+4) ≤ Y)
    (hextra : ((Fintype.card State₀ - Fintype.card X : ℕ):ℝ) * R^3 ≤ Fintype.card State₀)
    (hfee : ((err+fee:ℕ):ℝ) * R^3 ≤ Fintype.card State₀)
    (hcorr : ∀ t, 2 * ((corr t).rank : ℝ) * weight ≤ Fintype.card State₀) :
    ∃ data : LocalChain H m₁ N₁ s U r B Y R weight δ sample,
      data.Core = Core₀ ∧ data.A = A₀ ∧ data.Rep = Rep₀ := by
  obtain ⟨i,p,hip,hin,hp',hword⟩ := u.grid hbound
  have hcore := localMain u terms r n P b Y hP hb hoff hp hs hleft hright hd
    (fun t => (ht t).trans hR) hlen (fun t w h => (hw t w h).trans hB) hy
  have hM : ∀ l, (i * u.U₀ l * p - repeatedBlock Rep₀
      (Matrix.blockDiagonal (u.M l))).rank ≤ fee := by
    intro l
    apply le_trans _ (hcost l)
    simpa using hword [l]
  refine ⟨{ L := Ξ, X := X, Core := Core₀, A := A₀, Rep := Rep₀,
            Z := Z, main := u.U₀, terms := terms, corr := corr, out := out, input := input,
            read := read, i := i, p := p, hip := hip, M := u.M, fee := fee, err := err,
            hX := hX, ht := ht, hlen := hlen, hw := hw, hc := hc, ho := ho, hi := hi,
            hp := hp', hin := hin, hZ := hZ, split := split, hM := hM, hcore := hcore,
            hextra := hextra, hfee := hfee, hcorr := hcorr }, rfl, rfl, rfl⟩

end Q484.TraceNext
