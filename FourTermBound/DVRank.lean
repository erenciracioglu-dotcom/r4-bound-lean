module

public import FourTermBound.DVDimension

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


def rank (p : ℕ) := p^600
def freeCols (p : ℕ) := p^610
def pairs (p : ℕ) := p^160
def realPairs (p : ℕ) := p^680
def vars (p n d₁ u : ℕ) := n+32 + freeCols p + 2*d₁*realPairs p + u
def Dprime (r : ℕ) := 256*r^2
def Sstar (d r : ℕ) := d*r*Dprime r
def Nstar (d r : ℕ) := 8*r^2 + 4*r*Sstar d r + 10

variable {p d n d₁ u d₀ k₀ r : ℕ}

lemma intermediate (hp : 100 ≤ p) (hn : n ≤ p^187) (hd : d ≤ p^12) : n+d ≤ p^190 := by
  have h := npow_gain hp (by decide : 187 < 190)
  have g := npow hp (by decide : 12 ≤ 187)
  omega

lemma r_bound (hp : 100 ≤ p) (ha : d₁ ≤ p^12) (hb : d₀ ≤ p^140) (hc : k₀ ≤ p^10) :
    d₁+(d₀+k₀) ≤ p^141 := by
  have h := npow_gain hp (by decide : 140 < 141)
  have g := npow hp (by decide : 12 ≤ 140)
  have f := npow hp (by decide : 10 ≤ 140)
  omega

/-- The individual D' exponent in the manuscript holds from 256 on. -/
lemma D_sharp (hp : 256 ≤ p) (hr : r ≤ p^141) : Dprime r ≤ p^283 := by
  have ht : r^2 ≤ p^282 := by rw [sq]; exact npow_mul hr hr rfl
  rw [Dprime, show (283:ℕ) = 282+1 from rfl, pow_succ p 282, mul_comm (p^282)]
  exact Nat.mul_le_mul hp ht

lemma S_bound (hp : 256 ≤ p) (hd : d₁ ≤ p^12) (hr : r ≤ p^141) :
    Sstar d₁ r ≤ p^436 :=
  npow_mul (npow_mul hd hr (show 12+141=153 from rfl)) (D_sharp hp hr) rfl

lemma N_bound (hp : 256 ≤ p) (hd : d₁ ≤ p^12) (hr : r ≤ p^141) :
    Nstar d₁ r ≤ p^580 := by
  have h : r^2 ≤ p^282 := by rw [sq]; exact npow_mul hr hr rfl
  have g := npow_mul hr (S_bound hp hd hr) (show 141+436=577 from rfl)
  have h₀ : 100 ≤ p := by omega
  have h₁ := npow h₀ (by decide : 282 ≤ 577)
  have h₂ := npow_gain h₀ (by decide : 577 < 580)
  have h₃ := npow_one h₀ 577
  rw [Nstar, mul_assoc 4]
  omega

lemma mixed_bound (hp : 100 ≤ p) (hn : n ≤ p^190) (hu : u ≤ p^173) (hr : r ≤ p^141) :
    2*r*(n+u) ≤ p^333 := by
  have h := npow hp (by decide : 173 ≤ 190)
  have h₁ := npow_gain hp (by decide : 190 < 191)
  have g := npow_mul hr (show n+u ≤ p^191 by omega) (show 141+191=332 from rfl)
  have h₂ := npow_gain hp (by decide : 332 < 333)
  rw [mul_assoc]
  omega

lemma dq_three (hp : 256 ≤ p) (hn : n ≤ p^190) (hd : d₁ ≤ p^12)
    (hu : u ≤ p^173) (hr : r ≤ p^141) :
    Nstar d₁ r + 2*n + 2*r*(n+u) + 2 ≤ rank p := by
  have h : 100 ≤ p := by omega
  have a := N_bound hp hd hr
  have b := mixed_bound h hn hu hr
  have c := npow h (by decide : 190 ≤ 580)
  have e := npow h (by decide : 333 ≤ 580)
  have f := npow_gain h (by decide : 580 < 600)
  have g := npow_one h 580
  unfold rank
  omega

lemma dq_two (hp : 100 ≤ p) (hn : n ≤ p^190) (hd : d ≤ p^12) : 2*(n+d+6) ≤ rank p := by
  have h := npow hp (by decide : 12 ≤ 190)
  have h₁ := npow_gain hp (by decide : 190 < 600)
  have h₂ := npow_one hp 190
  unfold rank
  omega

lemma dq_one (hp : 100 ≤ p) (hn : n ≤ p^190) (hd : d ≤ p^12) :
    100*(rank p+n+d+p^2+1) ≤ freeCols p := by
  have h := npow hp (by decide : 12 ≤ 600)
  have h₁ := npow hp (by decide : 190 ≤ 600)
  have h₂ := npow hp (by decide : 2 ≤ 600)
  have h₃ := npow_one hp 600
  have ha := npow_gain hp (by decide : 600 < 601)
  have hb := npow_gain hp (by decide : 601 < 610)
  unfold rank freeCols
  omega

lemma dt_square (hp : 100 ≤ p) (hn : n ≤ p^190) (hu : u ≤ p^173)
    (hd : d₁ ≤ p^12) (hr : d₁+(d₀+k₀) ≤ p^141) :
    (d₁+(d₀+k₀)*(1+n+32+u))^2 ≤ p^666 := by
  have h := npow hp (by decide : 173 ≤ 190)
  have h₁ := npow_gain hp (by decide : 190 < 191)
  have h₂ := npow_one hp 190
  have h₃ := npow_mul (show d₀+k₀ ≤ p^141 by omega) (show 1+n+32+u ≤ p^191 by omega)
    (show 141+191=332 from rfl)
  have h₄ := npow hp (by decide : 12 ≤ 332)
  have h₅ := npow_gain hp (by decide : 332 < 333)
  have e : d₁+(d₀+k₀)*(1+n+32+u) ≤ p^333 := by omega
  rw [sq]
  exact npow_mul e e rfl

lemma dt_real (hp : 100 ≤ p) (hn : n ≤ p^190) (hu : u ≤ p^173)
    (hd : d₁ ≤ p^12) (hr : d₁+(d₀+k₀) ≤ p^141) :
    6 + (d₁+(d₀+k₀)*(1+n+32+u))^2 ≤ realPairs p := by
  have h := dt_square hp hn hu hd hr
  have a := npow_gain hp (by decide : 666 < 680)
  have b := npow_one hp 666
  unfold realPairs
  omega

lemma dj_pairs (hp : 100 ≤ p) (hd : d ≤ p^12) (hD : d₀ ≤ p^140) {C : ℕ} (hc : C ≤ p) :
    C*d*(1+d₀) ≤ pairs p := by
  have h := npow_gain hp (by decide : 140 < 141)
  have h₁ := npow_one hp 140
  have a := npow_mul (show C ≤ p^1 by simpa) hd (show 1+12=13 from rfl)
  exact (npow_mul a (show 1+d₀ ≤ p^141 by omega) (show 13+141=154 from rfl)).trans
    (npow hp (by decide : 154 ≤ 160))

lemma vars_bound (hp : 100 ≤ p) (hn : n ≤ p^190) (hd : d₁ ≤ p^12) (hu : u ≤ p^173) :
    vars p n d₁ u ≤ p^700 := by
  have h := npow_mul hd (le_rfl : p^680 ≤ p^680) (show 12+680=692 from rfl)
  have a := npow hp (by decide : 173 ≤ 692)
  have b := npow hp (by decide : 190 ≤ 692)
  have c := npow hp (by decide : 610 ≤ 692)
  have e := npow_gain hp (by decide : 692 < 700)
  have f := npow_one hp 692
  rw [vars,freeCols,realPairs,mul_assoc 2]
  omega

end FourTerm
