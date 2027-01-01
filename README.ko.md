# 골드바흐 연구

[English](README.md) · [원고와 소스](papers/README.md) · [선행 연구와 최근 AI 증명 사례](docs/research.ko.md) · [Lean 검증 기록](verification/README.md) · [유한 실험](experiments/README.md)

**강한 골드바흐 추측은 여전히 미해결이다.** 이 프로젝트는 짝수 $N$을 고정하고 소수 $p$와 그 반사상 $N-p$가 동시에 소수일 조건을 연구한다. 현재 Lean으로 검증한 주요 성과는 약수합의 계수 복원과 소수를 덮는 함수의 비용에 관한 정리다.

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

* **Lean 검증**을 마친 범위는 고정된 $C>1$, $0<\gamma<1$에 대해 $D\le X^\gamma$이고 $X$가 충분히 큰 경우다. [소수 사이 간격을 쓰는 유한 조건](Goldbach/GapRecovery.lean)과 [정수 선형결합의 존재](Goldbach/IntegerInverse.lean)도 확인했다.
* [지필 원고](papers/prime-gaps-rank.pdf)에서는 [Jia의 짧은 구간 정리](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf)를 사용해 임의의 고정된 $\varepsilon>0$에 대해 $D\le X/(\log X)^{20/19+\varepsilon}$까지 넓혔다. 한편 $C=2$, $D=X/(c\log X)$이고 $0<c<1$이 고정돼 있으면 충분히 큰 $X$에서 모든 성분이 0인 열이 생긴다. 정확히 어디까지 복원되는지는 열려 있다.
* [작은 사례와 검산 코드](experiments/rank/README.md)는 복원에 성공하는 예와 열이 서로 종속되는 예를 함께 보여 준다.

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

[세 명제](Goldbach/Statements.lean)는 Mathlib만 가져온다. [연결 증명](Goldbach/Bridges.lean)에서 각각의 명제를 증명한다. [검증 안내](verification/README.md)에 도구 버전, 외부 검사기 실행법, 지필 증명으로 남은 범위를 기록했다.

OpenAI Codex가 증명 탐색, 선행 연구 조사, 원고 작성, 형식화와 검산에 참여했다. 현재 공개물은 검토용 초안이다. 기존 문헌 대비 최초성과 독립적인 전문가 심사는 아직 확인되지 않았다.
