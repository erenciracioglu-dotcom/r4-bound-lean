module

public import FourTermBound.DVDDRect
public import FourTermBound.DVDEVariation
public import FourTermBound.DVProductModes
public import FourTermBound.DVReflection

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DJ
variable {F : Test d k} {g : Orbit n d k} {j : Pt k} {T : Vec d → ℂ}
  {P P' : Progressions n}

open DD DH
open DH.ScalarPartner

def center (g : Orbit n d k) (j : Pt k) := fun x => rowValue j (g.Z x)

lemma center_poly (g : Orbit n d k) (j : Pt k) : Quadratic (center g j) :=
  Quadratic.sum univ _ fun i => (g.quad i).mul_left _

def Record (P : Progressions n) (F : Test d k) (g : Orbit n d k) (j : Pt k) (L : ℝ) :=
  DD.Output P.box (projectedLaw F.G j) (direction (P.reindex g)) (center (P.reindex g) j) L

lemma read_eq (h : DJ.Mode F b j T) (g : Orbit n d k) (y : Pt n) :
    reading (cut T) (projectedLaw F.G j) (direction g y+g.X 0)
      (center g j y) = modeValue g j T y := by
  rw [(Split.cov h).exact_sum]
  change T (g.X y - g.X 0 + g.X 0) * _ = _
  rw [sub_add_cancel]
  rfl

lemma proj_low (hf : Data F b) (hb : 100 ≤ b) (ht : DJ.Mode F b j T) :
    LowLaw (projectedLaw F.G j) (10*b^6) := by
  have h₁ : b ≤ b^5 := le_self_pow₀ (by linarith only [hb]) (by decide)
  have h₂ : b^5 ≤ b^6 := pow_le_pow_right₀ (by linarith only [hb]) (by decide)
  exact low_raise (projected_low F.G j (law_height hf le_rfl)
    (hf.central.trans h₁) ht.small) (by linarith only [hb,h₁,h₂])

lemma read_amp (hf : Data F b) (hb : 100 ≤ b) (ht : DJ.Mode F b j T) :
    Amplitude (cut T) (10*b^6) := by
  have hh : LocalBound T (exp b) := ⟨(exp_pos _).le,ht.cap,ht.lip⟩
  apply hh.compact
  have hl : b ≤ b^6 := le_self_pow₀ (by linarith only [hb]) (by decide)
  apply le_trans _ (exp_monotone (show b+b ≤ 10*b^6 by linarith only [hl,hb]))
  rw [exp_add]
  nlinarith only [add_one_le_exp b,hb,hf.horiz]

theorem record (hf : Data F b) (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b)
    (ht : DJ.Mode F b j T) (hl : P.box.Long (30000*(2*b)^3*(10*b^6)))
    (hh : exp (-(2*b^6)) ≤ ‖cavg P.support (modeValue g j T)‖) :
    Nonempty (Record P F g j (200000*(2*b)^3*(10*b^6))) := by
  have h₁ : b ≤ b^6 := le_self_pow₀ (by linarith only [hb]) (by decide)
  have hs : Rect.Size P.box d (2*b) (10*b^6) := by
    refine ⟨by linarith only [hb],?_,by linarith only [h₁,hb],by linarith only [h₁,hb],hl⟩
    change ((n+d:ℕ):ℝ) ≤ _
    rw [Nat.cast_add]
    linarith only [hn,hf.horiz]
  apply hs.factor (c:=(P.reindex g).X 0) (proj_low hf hb ht)
    (center_poly _ _) (read_amp hf hb ht)
  apply (exp_monotone (by linarith only [h₁,hb] : -(10*b^6) ≤ -(2*b^6))).trans
  rw [P.average] at hh
  simpa only [observed,read_eq ht,modeValue,Progressions.reindex] using hh

end DE
end FourTerm
