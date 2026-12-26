module

public import FourTermBound.DVDCDiscrepancy
public import FourTermBound.DVDCLocalize

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {A B C D : Form G}

open scoped ComplexConjugate
variable {μ : G → ℝ} {χ ψ : G → ℂ}


variable {α : Type} [Fintype α] {u : ℂ} {W : α → ℂ} {X : α → G}
  {H : G × G → ℂ}

variable (hq : 0 < q) (he : Even q) (hc : 1 ≤ c)
  (hμ : Tests q c μ) (hH : Char H) (h : Quad A B C D)

open DG

def paired (K : Pairing G) : Pairing (G × G) where
  χ x y := K.χ x.1 y.1 * K.χ x.2 y.2
  symm x y := by rw [K.symm x.1,K.symm x.2]
  add x y z := by simp only [Prod.fst_add,Prod.snd_add,K.add,mul_mul_mul_comm]
  norm x y := by rw [norm_mul,K.norm,K.norm,mul_one]
  separates x hx := by
    by_contra! h
    apply hx
    apply Prod.ext
    · by_contra hn
      obtain ⟨y,hy⟩ := K.separates x.1 hn
      exact hy (by simpa only [K.zero,mul_one] using h (y,0))
    by_contra hn
    obtain ⟨y,hy⟩ := K.separates x.2 hn
    exact hy (by simpa only [K.zero,one_mul] using h (0,y))

omit [Fintype G] in
lemma character (K : Pairing G) (ξ : G) : Char (fun x => conj (K.χ ξ x)) :=
  ⟨fun x => by rw [RCLike.norm_conj,K.norm],fun x y => by rw [K.add,map_mul]⟩

include hq he hc hμ h in
lemma Tests.flat (K : Pairing G) :
    (paired K).Flat (deviation A B C D μ) (416*excess c) := by
  intro ξ
  simp only [Pairing.coeff,mul_comm (deviation _ _ _ _ _ _)]
  exact discrepancy hq he hc hμ (character (paired K) ξ) h

include hq he hc hμ h in
theorem Tests.support [DecidableEq G] (K : Pairing G)
    {S : Finset (G × G)} (hp : S.Nonempty) (z : G × G)
    (hz : ∀ x ∈ S, ∀ y ∈ S, deviation A B C D μ (x-y+z) = -1) :
    ratio S ≤ 416*excess c :=
  localize (hμ.flat hq he hc h K) hp hz

end DC
end FourTerm
