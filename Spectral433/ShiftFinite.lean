import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted factorial sieve for A068869

Derived from Brocard/Check.lean and witnesses.mjs by Alex Berish, Azerite Labs (2026).
https://github.com/alex-berish/maths/tree/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan
Apache License 2.0. See BerishLICENSE and BerishNOTICE.
Each test here uses n! + n². The checker generates all witnesses internally by modular arithmetic.
-/


/-!
A factorial sieve computing witnesses from a fixed list of small exponents.
The checker accepts arbitrary natural inputs. It never assumes that a
modulus is prime, that a witness generator is correct, or that a
purported restart residue was calculated correctly.
-/
namespace ShiftSieve

/-- An elementary infinite descent, even for a composite modulus. -/
theorem no_minus_one (d : ℕ) (hd : d % 4 = 3) (x : ℕ) :
    ¬ d ∣ x * x + 1 := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    intro h
    have hd0 : 0 < d := by omega
    let r := x % d
    have hr : r < d := Nat.mod_lt x hd0
    have hm : (r * r + 1) % d = 0 := by
      rw [Nat.add_mod, show r * r % d = x * x % d from (Nat.mul_mod x x d).symm,
        ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd h
    have he : ∃ y < d, y % 2 = 0 ∧ (y * y + 1) % d = 0 := by
      by_cases ev : r % 2 = 0
      · exact ⟨r, hr, ev, hm⟩
      let y := d - r
      have hy : y + r = d := by omega
      refine ⟨y, by omega, by omega, ?_⟩
      have eq : y * y + 1 + d * r = r * r + 1 + d * y := by rw [← hy]; ring
      calc
        (y * y + 1) % d = (y * y + 1 + d * r) % d := by simp
        _ = (r * r + 1 + d * y) % d := by rw [eq]
        _ = 0 := by simpa using hm
    obtain ⟨y, hy, even, div⟩ := he
    obtain ⟨e, eq⟩ := Nat.dvd_of_mod_eq_zero div
    have hey : y * y % 4 = 0 := by
      obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero even
      exact Nat.mod_eq_zero_of_dvd ⟨b*b, by ring⟩
    have he4 : e % 4 = 3 := by
      have H := congrArg (fun v => v % 4) eq
      change (y * y + 1) % 4 = (d * e) % 4 at H
      rw [Nat.add_mod, hey, Nat.mul_mod d e, hd] at H
      omega
    have hlt : e < d := by
      by_contra! bad
      have h1 := Nat.mul_le_mul_left d bad
      have h2 := Nat.mul_le_mul hy hy
      have h3 : 0 < e := by omega
      have h4 := Nat.mul_le_mul_left d h3
      by_cases zy : y = 0
      · simp [zy] at eq
        rw [Nat.mul_one] at h4
        omega
      have yy : 1 ≤ y := by omega
      rw [Nat.succ_eq_add_one] at h2
      nlinarith only [h1, h2, yy, eq]
    exact ih e hlt he4 y ⟨d, eq.trans (Nat.mul_comm _ _)⟩



/-- The three bounded exponents greatly speed up reduction in the kernel. -/
def attempt (T z : ℕ) (q : ℕ × ℕ × ℕ) : Bool :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2
  let p := 4*(a*b*c)+3
  let t := ((((z%p)^a % p)^b % p)^c)%p
  (T % p == 0) && ((z*t*t+1) % p == 0)

def sweep (T : ℕ) (L : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, f => f+1
  | k+1, i, f =>
    if L.any (attempt T (f+i^2)) then sweep T L k (i+1) ((i+1)*f%T)
    else 0

theorem exclusion {T f i m : ℕ} {L : List (ℕ × ℕ × ℕ)} (hf : i.factorial % T = f)
    (ho : L.any (attempt T (f+i^2)) = true) (he : i.factorial + i^2 = m^2) : False := by
  obtain ⟨⟨a,b,c⟩,_,ok⟩ := List.any_eq_true.mp ho
  let p := 4*(a*b*c)+3
  let t := (((((f+i^2)%p)^a % p)^b % p)^c)%p
  have hd : 3 = p % 4 := by unfold p; omega
  have test : T % p = 0 ∧ ((f+i^2)*t*t+1) % p = 0 := by
    simpa only [attempt,p,t,Bool.and_eq_true,beq_iff_eq] using ok
  have hh : f % p = i.factorial % p := by
    rw [← hf, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero test.1)]
  have h1 : (m*t)*(m*t) + 1 = (i.factorial + i^2)*t*t + 1 := by rw [he]; ring
  apply no_minus_one p hd.symm (m*t)
  apply Nat.dvd_of_mod_eq_zero
  rw [h1]
  calc
    _ = ((f+i^2)*t*t+1) % p := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod (i.factorial+i^2), Nat.add_mod i.factorial,
          ← hh, ← Nat.add_mod f (i^2) p, ← Nat.mul_mod (f+i^2) t p,
          ← Nat.mul_mod ((f+i^2)*t) t p, ← Nat.add_mod ((f+i^2)*t*t) 1 p]
    _ = 0 := test.2

def Window (T i j f g : ℕ) : Prop :=
  i.factorial % T = f →
  j.factorial % T = g ∧
    ∀ n m : ℕ, i ≤ n → n < j → n.factorial + n^2 = m^2 → False

lemma join {T i j k f g h : ℕ} (l : Window T i j f g) (r : Window T j k g h) :
    Window T i k f h := by
  intro hf
  obtain ⟨hg, hl⟩ := l hf
  obtain ⟨hh, hr⟩ := r hg
  refine ⟨hh, ?_⟩
  intro n m hi hk he
  rcases lt_or_ge n j with hj | hj
  · exact hl n m hi hj he
  · exact hr n m hj hk he


lemma window_of_sweep (T k i f g : ℕ) (L : List (ℕ × ℕ × ℕ))
    (hc : sweep T L k i f = g+1) :
    Window T i (i+k) f g := by
  induction k generalizing i f with
  | zero =>
    rw [sweep] at hc
    simp only [Nat.add_zero]
    intro hf
    exact ⟨hf.trans (Nat.succ.inj hc), fun _ _ h₁ h₂ => False.elim (by omega)⟩
  | succ k ih =>
    rw [sweep] at hc
    split at hc
    next test =>
      intro hf
      have hnext : (i+1).factorial % T = (i+1)*f % T := by
        rw [Nat.factorial_succ, ← hf, Nat.mul_mod_mod]
      obtain ⟨hfin, rest⟩ := ih _ _ hc hnext
      rw [show i + (k+1) = i+1+k by omega]
      refine ⟨hfin, ?_⟩
      intro n m hi hn he
      by_cases ei : n = i
      · subst n
        exact exclusion hf test he
      · exact rest n m (by omega) hn he
    next => omega

def table : List (ℕ × ℕ × ℕ) := [(25, 29, 35), (26, 29, 34), (26, 31, 32), (29, 29, 31), (25, 25, 40), (23, 32, 35), (26, 29, 35), (28, 28, 34), (22, 28, 41), (25, 25, 41), (25, 26, 40), (22, 34, 35), (23, 31, 37), (26, 28, 37), (25, 31, 35), (25, 32, 34)]

def modulus : ℕ := 196658833895652611395491327003292356791854230419608152115087492123835378323157557

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block1 : Window modulus 1 4097 1 60299138120401273642131124521448069668243364368693502562309518127080682324938437 :=
  window_of_sweep modulus 4096 1 1 60299138120401273642131124521448069668243364368693502562309518127080682324938437 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block4097 : Window modulus 4097 8193 60299138120401273642131124521448069668243364368693502562309518127080682324938437 11543826915199625474409189598289320648191908829992827588078063176628416849885755 :=
  window_of_sweep modulus 4096 4097 60299138120401273642131124521448069668243364368693502562309518127080682324938437 11543826915199625474409189598289320648191908829992827588078063176628416849885755 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block8193 : Window modulus 8193 12289 11543826915199625474409189598289320648191908829992827588078063176628416849885755 75177253371887816394876079860872312066588292042954368170089428791200797231947800 :=
  window_of_sweep modulus 4096 8193 11543826915199625474409189598289320648191908829992827588078063176628416849885755 75177253371887816394876079860872312066588292042954368170089428791200797231947800 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block12289 : Window modulus 12289 16385 75177253371887816394876079860872312066588292042954368170089428791200797231947800 187149567064598940980214546278718701194475247558320569853164304343014978929493118 :=
  window_of_sweep modulus 4096 12289 75177253371887816394876079860872312066588292042954368170089428791200797231947800 187149567064598940980214546278718701194475247558320569853164304343014978929493118 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block16385 : Window modulus 16385 20481 187149567064598940980214546278718701194475247558320569853164304343014978929493118 110342980496802771771993260393304417410465582443788431053587189255377969173360507 :=
  window_of_sweep modulus 4096 16385 187149567064598940980214546278718701194475247558320569853164304343014978929493118 110342980496802771771993260393304417410465582443788431053587189255377969173360507 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block20481 : Window modulus 20481 24577 110342980496802771771993260393304417410465582443788431053587189255377969173360507 83985528278317438239144438259776252805951788210444148303153382692507817905910643 :=
  window_of_sweep modulus 4096 20481 110342980496802771771993260393304417410465582443788431053587189255377969173360507 83985528278317438239144438259776252805951788210444148303153382692507817905910643 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block24577 : Window modulus 24577 28673 83985528278317438239144438259776252805951788210444148303153382692507817905910643 182611477763779652377290066348965140760841767302173889078296102361819471771402401 :=
  window_of_sweep modulus 4096 24577 83985528278317438239144438259776252805951788210444148303153382692507817905910643 182611477763779652377290066348965140760841767302173889078296102361819471771402401 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block28673 : Window modulus 28673 32769 182611477763779652377290066348965140760841767302173889078296102361819471771402401 155733586280184363263764326928650571689671190846983475936222161198972779203037271 :=
  window_of_sweep modulus 4096 28673 182611477763779652377290066348965140760841767302173889078296102361819471771402401 155733586280184363263764326928650571689671190846983475936222161198972779203037271 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block32769 : Window modulus 32769 36865 155733586280184363263764326928650571689671190846983475936222161198972779203037271 166581771806474927199515392888646122800402593745356427662942798864433390929244314 :=
  window_of_sweep modulus 4096 32769 155733586280184363263764326928650571689671190846983475936222161198972779203037271 166581771806474927199515392888646122800402593745356427662942798864433390929244314 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block36865 : Window modulus 36865 40961 166581771806474927199515392888646122800402593745356427662942798864433390929244314 111045212471453798884454300026723269779866408371532068265795417480026916907058254 :=
  window_of_sweep modulus 4096 36865 166581771806474927199515392888646122800402593745356427662942798864433390929244314 111045212471453798884454300026723269779866408371532068265795417480026916907058254 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block40961 : Window modulus 40961 45057 111045212471453798884454300026723269779866408371532068265795417480026916907058254 5982111282791867152119867659159001337044550328980843141065798721659883693577843 :=
  window_of_sweep modulus 4096 40961 111045212471453798884454300026723269779866408371532068265795417480026916907058254 5982111282791867152119867659159001337044550328980843141065798721659883693577843 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem block45057 : Window modulus 45057 49153 5982111282791867152119867659159001337044550328980843141065798721659883693577843 146915942189656062544930433655835229808799076305559610353376824479005959186667878 :=
  window_of_sweep modulus 4096 45057 5982111282791867152119867659159001337044550328980843141065798721659883693577843 146915942189656062544930433655835229808799076305559610353376824479005959186667878 table (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem finite_no_square {n m : ℕ} (hn : 1 ≤ n) (hn' : n < 49152)
    (he : n.factorial + n^2 = m^2) : False := by
  have hw := (join (join (join block1 (join block4097 block8193)) (join block12289 (join block16385 block20481))) (join (join block24577 (join block28673 block32769)) (join block36865 (join block40961 block45057))))
  exact (hw (by decide)).2 n m hn (by omega) he

end ShiftSieve

#print axioms ShiftSieve.finite_no_square
