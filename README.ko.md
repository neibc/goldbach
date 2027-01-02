# 골드바흐 연구

[English](README.md) · [원고와 소스](papers/README.md) · [선행 연구와 최근 AI 증명 사례](docs/research.ko.md) · [Lean 검증 기록](verification/README.md) · [유한 실험](experiments/README.md)

**강한 골드바흐 추측은 여전히 미해결이다.** 이 프로젝트는 짝수 $N$을 고정하고 소수 $p$와 그 반사상 $N-p$가 동시에 소수일 조건을 연구한다. 현재 Lean으로 검증한 주요 성과는 약수합의 계수 복원, 모든 성분이 0인 열의 개수, 소수를 덮는 함수의 비용에 관한 정리다.

## 1978에서 약수 표 하나로 얻는 최고 점수는 얼마일까

$x+y=1978$, $660\le x\le1318$에서 두 수가 홀수이고 서로소이며 각각 어떤 소수의 제곱으로도 나누어지지 않는 순서쌍을 고른다. 202쌍 가운데 실제로는 **20쌍이 소수쌍**이다. 구간 전체에 실수 계수표 하나를 고정하고 $c_{11}=1$로 둔다.

$$
P(x,y)=\sum_{\substack{d\mid x,\ e\mid y\\1\le d,e\le7}}c_{de}.
$$

$y$가 소수일 때 $P(x,1)$을 더하고, $x$가 소수일 때 $P(1,y)$를 더한 뒤 모든 쌍에서 $P(x,y)$를 뺀다. 그러면 두 수가 모두 소수이면 1, 한쪽만 소수이면 0이 남는다. 둘 다 합성수인 72쌍에서만 $P\ge0$을 요구해도 이 점수는 소수쌍 개수의 하한이 된다.

| 구간 전체에 쓰는 계수표 | 가능한 최고 점수 |
|---|---:|
| 서로 다른 두 약수합의 곱까지 허용 | 0 |
| 두 약수에 따라 자유롭게 정하는 계수표 | 3 |
| 자유로운 계수표에 모든 쌍에서 $P\ge-s$라는 조건 추가, $s\ge0$ | $\min(3,6s)$ |

순서를 바꾸면 소수쌍이 서로 짝지어지므로 점수 3에서 적어도 4쌍이 있다는 결론을 얻는다. 점수 3을 얻은 표에서 음수는 $(823,1155)$와 그 반대 순서에서만 나타난다. [Lean 검증](verification/README.md#joint-divisor-tests)은 모든 실수 계수에 대한 최적성을 다룬다. [벌점을 적용한 경우](Goldbach/JointPrice.lean)와 [35개 사례의 독립 검산](experiments/joint/README.md)도 공개한다.

예를 들어 $N/3\le x\le 2N/3$에서 표 하나를 쓰고 양쪽 약수 범위를 $N^{1/7}$까지 늘려 보자. [새 원고의 정리 1](papers/joint-divisors.pdf#page=2)에 따르면 짝수 $N$이 커질 때 두 최적 점수의 주항은 모두 $-168\,\mathfrak S(N)(N/3)/\log^2 N$이다. 여기서 $\mathfrak S(N)$은 양수인 골드바흐 특이급수다. 이 범위에서는 최선의 점수조차 결국 음수가 되므로 이 방법만으로는 소수쌍의 존재를 보장할 수 없다. 이 점근 비교는 지필 증명이다.

## 큰 수에서 읽은 합으로 작은 계수를 찾을 수 있을까

홀수이면서 어떤 소수의 제곱으로도 나누어지지 않는 수만 고른다. 이 조건을 만족하는 $X<n\le CX$에서 다음 합을 관측한다.

$$
A(n)=\sum_{\substack{d\mid n\\d\le D}}a_d .
$$

예를 들어 $X=24$, $C=2$, $D=5$라면 가능한 약수는 $1,3,5$다. 관측값 세 개로 계수를 모두 찾는다.

| 관측한 수 | 관측값 | 복원식 |
|---|---|---|
| $29$ | $a_1$ | $a_1=A(29)$ |
| $33=3\cdot11$ | $a_1+a_3$ | $a_3=A(33)-A(29)$ |
| $35=5\cdot7$ | $a_1+a_5$ | $a_5=A(35)-A(29)$ |

나눗셈이 필요 없다. 이 성질을 일반화한 것이 행렬 $M_{n,d}=\mathbf{1}_{d\mid n}$의 **정수 왼쪽 역행렬**이다. 정수 행렬 $B$로 $BM=I$를 만들면 모든 계수를 관측값의 정수 선형결합으로 복원할 수 있다.

[소수 간격과 약수 행렬 원고](papers/prime-gaps-rank.pdf)에서는 $C>1$을 고정하고 $1\le D\le X$에 대해 $Y=X/D$라 쓴다.

* **모든 계수 복원**은 임의의 고정된 $0<\gamma<1$에 대해 $D\le X^\gamma$이고 $X$가 충분히 크면 가능하다. [이 결과](Goldbach/PowerInverse.lean)는 Lean으로 검증했다. 원고는 임의의 고정된 $\varepsilon>0$에 대해 $D\le X/(\log X)^{20/19+\varepsilon}$까지 범위를 넓힌다. [Lean 증명](Goldbach/LogRecovery.lean)은 거의 모든 짧은 구간에 소수가 있다는 추정을 명시적 가정으로 둔다. 그 추정의 근거는 [Jia의 논문 21쪽](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=1)이다.
* **일부 열을 제외한 복원**에는 더 약한 조건으로도 충분하다. $A>0$을 임의로 고정하고 $Y$가 충분히 크면, 열을 최대 $D/Y^A$개 제외한 행렬에 정수 왼쪽 역행렬이 존재한다. 위의 짧은 구간 추정까지 쓰면 작은 고정값 $\varepsilon>0$에 대해 그 상한을 $D\exp(-Y^{19/20-\varepsilon}\log Y)$로 낮출 수 있다. [두 버전의 Lean 증명](Goldbach/GapTail.lean) 모두 제외할 열을 한 번만 정한다. 제외한 열의 계수는 0으로 놓고 나머지를 복원한다.
* **모든 성분이 0인 열**에서는 계수를 알아낼 수 없다. $D=X/(c\log X)$이고 $c>0$이 고정돼 있을 때 $\nu=1-c(C-1)$라 쓰자. $\nu>0$이면 이런 열은 $X^{\nu+o(1)}$개다. $\nu<0$이면 충분히 큰 $X$에서 하나도 없다. $\nu=0$에서는 임의의 고정된 $\beta>0$에 대해 결국 $X^\beta$개 미만이라는 상한을 얻었다. [Lean 검증](Goldbach/Bridges.lean)은 여기까지다. 더 정밀한 추정은 원고 정리 2에 있다.

0인 열이 없어도 복원이 실패할 수 있다. $X=10$, $C=2$, $D=5$에서 3과 5의 열은 둘 다 15에서만 1이므로 구별할 수 없다. [검산 코드](experiments/rank/README.md)로 작은 예들을 확인할 수 있다. 전체 계수 복원의 정확한 경계는 열려 있다.

## 빈 열의 개수와 제타함수 영점은 어떻게 이어질까

[임계 구간 원고](papers/critical-columns.pdf)는 모든 성분이 0인 열을 빈 열이라고 부르고 개수를 $N$이라 쓴다. $X=16$, $C=2$, $Y=\log 16$일 때 5의 홀수 배수 중 $(16,32]$에 들어가는 수는 25뿐이다. 25는 제곱인수를 가지므로 행에서 제외된다. 결국 5에 해당하는 열은 비어 있다.

$Y=X/D$, $\psi(x)=\sum_{p^j\le x}\log p$로 두자. 합은 소수의 거듭제곱에 걸친다. $C>1$을 고정하고 $Y$가 무한히 커질 때 모든 $X>0$에 대해 균일하게 [다음 식을 Lean으로 증명했다](Goldbach/CriticalCount.lean).

$$
\log(1+N)=\left(\log X-\inf_{u\ge Y}\{\psi(Cu)-\psi(u)\}-\sqrt Y\right)_+ +o(\sqrt Y).
$$

여기서 $(z)_+=\max(z,0)$이다. 서로 다른 소수 두 개를 곱한 배수까지 막는 비용 중 $\psi$에 반영되지 않은 부분이 $\sqrt Y$이다. $N=0$을 판정할 때는 별도로 증명한 지수 상계를 쓴다. $X$가 매우 커도 성립하는 이유는 [먼 구간에서의 단사](Goldbach/FarDivisors.lean)에 있다. 열 번호에서 강제로 들어가는 소인수들을 나누면 홀수가 남는다. 여기에 구간 번호만큼 2를 곱해도 원래 열을 찾아낼 수 있다.

**자연수로 쓴 판정 조건**에서 $C=2$, $m=n^2$, $Y=m$, $X=\lfloor(m+1)^{m^2}/m^{m^2}\rfloor$로 정하고, 이때의 빈 열 수를 $N_n$이라 쓴다.

> 정수 $k\ge1$을 하나 고정할 때마다 충분히 큰 모든 $n$에서 $1+N_n\le2^a$와 $a^k\le n^{k+1}$을 동시에 만족하는 정수 $a\ge0$가 존재한다.

**이 정수 조건과 리만 가설의 동치를 Lean으로 증명했다.** [정리 `arithmeticTest_iff_RiemannHypothesis`](Goldbach/VonKochBridges.lean)는 [정수 조건](Goldbach/CriticalStatements.lean)을 Mathlib의 `RiemannHypothesis`와 연결한다. 이 연구에서 어느 한쪽이 참이라는 결론은 얻지 않았다.

정수 조건에서 출발하는 [증명](Goldbach/CriticalBridges.lean)은 $X=2^{n^2}$, $Y=\log X$에서의 성장률 상계를 거친다. 반대 방향에서는 리만 가설을 가정하고, 고정된 각 $1/2<b<1$에 대해 모든 $x\ge3$에서 $\lvert\psi(x)-x\rvert\le K_b x^b$임을 [직접 증명했다](Goldbach/PsiRecovery.lean). 원고 3.3절은 이 증명을 따라간다.

[정수 검산 자료](experiments/critical/README.md)에 따르면 $N_{243}=N_{245}=0$, $N_{244}\ge787{,}395$, $N_{733}>2^{158}$이다. 뒤의 두 값은 하한이다. 무한히 많은 표본에 관한 진동과 분포는 별도의 지필 논증을 사용한다.

### 매번 한 지점에서 빈 열이 있는지만 물어도 될까

진법의 밑 $g\ge2$를 고정하고 $\ell$을 이 진법에서 $n$의 자릿수로 둔다. $q\ge1$일 때 $A(q)=\lfloor(1+1/q)^{q^2}\rfloor$이고 $A(0)=1$로 정한다.

$$
h=n\ell^5,\qquad L=A(\max(n^2-h,0)),\qquad R=A(n^2+h).
$$

$W(X)$는 **모든 홀수 무제곱수** $1\le a\le X/n^2$에 대해 $(X,2X]$에 홀수 무제곱수인 $a$의 배수가 하나 이상 있다는 뜻이다. 다음 [두 조건](Goldbach/BinaryStatements.lean)이 각각 리만 가설과 동치임을 [Lean으로 증명했다](Goldbach/ColumnSwitch.lean).

* 충분히 큰 모든 $n$에서 $W(L)$이 성립한다.
* 충분히 큰 모든 $n$에서 정수 $1\le X\le L$이면 언제나 $W(X)$가 성립하고 정수 $X\ge R$이면 언제나 실패한다.

두 조건 모두 진법에 따라 시작점이 달라질 수 있다. $n=2$에서 $X=35$이면 열 7이 비는데 $X=39$에서는 모든 열에 배수가 있다. 이처럼 판정 결과는 $X$에 따라 되돌아올 수 있다. 리만 가설에서 두 조건을 유도할 때는 [적분 경로를 바꾸는 증명](Goldbach/LogarithmicLoss.lean)으로 $\psi(x)$의 오차를 $O(\sqrt{x}\log^4 x)$까지 줄였다.

이진법은 리만 가설을 쓰지 않고 **$2\le n\le21{,}701{,}388$에서 두 범위 모두** [증명했다](Goldbach/FiniteBinary.lean). 이 중 $2\le n\le6{,}436{,}343$에서는 왼쪽에 검사할 열이 없다. $n=6{,}436{,}344$부터 왼쪽 끝점 $L$에서도 검사할 열이 생긴다. $n=1$은 왼쪽 조건이 거짓이다. 이 범위는 행렬의 지수에 관한 것이다. 골드바흐의 짝수 검증 범위와는 별개다. [다른 진법의 사례](experiments/critical/README.md)는 정수 연산으로 검산했다. $n=733,999$에서는 [빈 열이 처음 나타났다가 사라지는 구간](experiments/critical/first.py)도 정확히 구했다.

## 짧은 약수합으로 소수를 얼마나 가려낼 수 있을까

위 조건에서 $C=2$, $D=X^\alpha$, $0<\alpha<1/2$로 두자. 소수에서 1이 되는 함수 $0\le F\le1$을 실수 계수의 약수합으로 근사한다고 하자. 전체 절대오차가 $o(X/\log X)$이고 $F$가 취하는 값의 종류가 고정된 $h$개 이하라면

$$
\frac{\log X}{X}\sum_{\substack{X<pq\le2X\\2<p<q\ \mathrm{prime}}} F(pq)
\longrightarrow\infty .
$$

즉, 서로 다른 두 소수의 곱에서 생기는 가중치의 합을 소수 개수와 같은 규모로 묶어 둘 수 없다. 각 값은 $X$에 따라 달라져도 된다. [원고 정리 2](papers/divisor-cost.pdf)와 [Lean 증명](Goldbach/Levels.lean)은 이 결론과 더 강한 균일 분리 부등식을 다룬다.

## 소수쌍으로 돌아갈 때 남는 문제

[합성수 색 원고](papers/composite-colors.pdf)는 서로소인 소수쌍의 로그 가중합을 합성수만 쓰는 부호 있는 합으로 주어진 오차 안에서 옮긴다. 짝수 하나를 고정할 때 여덟 추정의 오차 상한을 $E$라고 하자. 한 합성수 집합의 자기 상관합이 기준값을 $3E$보다 크게 넘으면 그 짝수를 표현하는 소수쌍이 존재한다. 이 충분조건을 **모든 충분히 큰 짝수**에 대해 확보하는 문제가 남았다. [남은 부등식](docs/research.ko.md)은 아직 증명하지 못했다.

[누락 모형](papers/missing-sums.pdf)에서는 여러 합성수 집합을 만들어 정해진 분포 검사를 동시에 만족시킨다. 그중 한 집합 $\mathcal P$에서는 무한히 많은 짝수가 두 원소의 합으로 표현되지 않는다. [반사 검사에 쓰는 집합과 입력](docs/research.ko.md)은 역할이 다르다. 실제 소수에 대한 반례는 얻지 않았다.

## 재현 방법

[Elan](https://github.com/leanprover/elan)과 Python 3.10 이상을 갖춘 환경에서 저장소 최상위 폴더로 이동해 실행한다.

```sh
lake exe cache get
lake --wfail build Goldbach
lake env python3 -B tools/verify.py
python3 -B tools/check_examples.py
```

[기존 일곱 명제](Goldbach/Statements.lean)는 Mathlib만 가져온다. 이 중 두 명제가 짧은 구간 추정을 가정한다. [연결 증명](Goldbach/Bridges.lean)에서 각각의 명제를 증명한다. [임계 구간의 아홉 명제](Goldbach/CriticalStatements.lean)와 [빈 열의 유무에 관한 세 명제](Goldbach/BinaryStatements.lean)도 Mathlib만 가져온다. [검증 안내](verification/README.md)에 도구 버전, 외부 검사기 실행법, 지필 증명으로 남은 범위를 기록했다.

OpenAI Codex가 증명 탐색, 선행 연구 조사, 원고 작성, 형식화와 검산에 참여했다. 현재 공개물은 검토용 초안이다. 기존 문헌 대비 최초성과 독립적인 전문가 심사는 아직 확인되지 않았다.
